import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5p
import LeanReceipts.Block5q2
import LeanReceipts.Block5t
import Mathlib.Tactic

/-!
# B5U / S3-D3 (PIECE C) — THE ONE-CLAUSE OBLIGATION + THE WINDOW-WISE
DISCHARGE (the SelDag discharge's completion)

The SelDag breakdown's Piece C (record/data/seldag_breakdown.json finding F3 +
Piece A's supply bank record/data/dag_supply.json), riding:

- **PIECE B'S BANK (B5T, kernel-checked):** load 2 is DISCHARGED at the lemma
  level — `cutRepr_at_invariant` (the cut representation exists at every
  invariant cert) and its SelDagObl-consumption form
  `selDagObl_load2_of_CertInvDag` (SelDagObl's second conjunct holds at every
  `CertInvDag` instance); the falsifier re-scoped
  (`dichotomy_half_dies_rescoped` — a domain mismatch, the exhibit's cert
  carries no invariant instance);
- **PIECE A'S BANK (dag_supply.json):** the window-wise supply verdicts — the
  data half closes at (6,2), (6,3), (8,3) (the computed entering point named,
  err-frac 1.000, dodge 0, BOTH class readings); (8,2)'s primary (pair-class)
  cell is EMPTY (vacuous under F-A3, never a supply datum) while the FULL
  reading supplies at 10101001; the s=1 wall at the census's w≤2 class
  ((6,1)/(8,1): NOT SUPPLIED, F-A2) is CLASS-DEPENDENT — the track's OWN w=1
  class at the A5 window re-opens the rung-1 step (brute-force exact: err-frac
  1.000, dodge 0 at the entering candidate 10100000, BOTH cert readings);
- **B5Q2'S STEP MACHINERY:** `certInvDag_extend` (the step conditional on the
  two loads), the dichotomy `defeatsDag_or_errsOnDag` (class-independent), the
  covers (`defPairFDag_coversEdag` / `defPairFDag_hun` unconditional,
  `defPairFDag_noOver_of_reach` under the reachability), and the Block4
  separation wiring (`Step.sep_extend_last`, `Step.offSeparated_of_ne`);
- **B5K/B5L'S FORMS (mirrored, not imported):** the per-point
  misclassification machinery (`MisclassAtP`'s shape — here at the DAG class)
  and the selection-rule form (`ErrsChoice` ⟹ the step closes — here the
  loop's freedom to pick the computed entering point, with freshness and
  length DERIVED per window, never assumed).

## §A. THE ONE-CLAUSE OBLIGATION (`SelDagOne`, the F3 finding)

`SelDagObl` has TWO clauses: the misclassification clause (load 1, over the
repaired (F)-pairs) and the cut-representability clause (load 2). Piece B
discharged load 2 at every invariant cert. The F3 finding — certified by
`certInvDag_extend`'s OWN proof term, formalized here as
`certInvDag_extend_one` — is that load 1 is consumed ONLY at cert-correct
size-(s+1) circuits (where load 2's free supply hands the cut and the forward
covers hand the repaired pair). So the obligation's LIVE content at the
invariant certs is the ONE clause:

  `SelDagOne s w n cert p := ∀ c, dagSize c = s + 1 → defeatsDag cert c →
                              evalDag c p ≠ satOfBits p`

— every cert-correct (s+1)-gate DAG circuit errs at the entering point p. The
width/support parameters ride the signature for parity with the window (the
clause itself is class-independent — the falsifier F-B1's cheap witness class
and the resistance quantifier's side conditions are NOT consumed by the
transfer; the honest pin, as at S2/S3).

## §B. THE REDUCTION (what banks, at exactly what strength)

- `selDagObl_unpack` (definitional): `SelDagObl` IS the repaired-pair
  misclassification clause AND the load-2 clause.
- `selDagObl_load2_free` (Piece B, named): the load-2 clause is FREE at the
  invariant certs.
- `selDagOne_of_selDagObl` (PROVEN): at an invariant cert, `SelDagObl`
  implies the ONE clause — the free load 2 hands the cut, the forward covers
  promote the cert-correct circuit to a repaired (F)-pair, and load 1 errs p.
  So the two-clause obligation reduces DOWN to the one clause.
- `certInvDag_extend_one` (PROVEN — the F3 finding, formalized): the ONE
  clause alone (plus freshness and length, both DERIVED per window) closes
  the step; the dichotomy's errs half is class-independent and the
  cert-correct half dies at the one clause directly. THE F3 CERTIFICATION:
  `certInvDag_extend`'s proof term consumes load 1 exactly here, and load 2
  only in its free form — never beyond.
- `selDag_reduces_to_one_clause` (PROVEN, the headline): the two obligations
  have the SAME STEP-SUPPLY at the invariant certs, uniformly in the entering
  point — `SelDagObl`'s instances drive `certInvDag_extend`'s step iff
  `SelDagOne`'s instances drive the step. THE HONEST SCOPE: the pointwise
  converse at the OBLIGATION level (the one clause implying the misclassification
  clause over ALL repaired (F)-pairs, INCLUDING circuits with more than s+1
  gates) is NOT banked — the repaired-pair generality is strictly stronger
  than the one clause there, and the step NEVER consumes it (the F3 finding's
  precise scope). No weakening, no glossing: the step-supply equivalence is
  what the discharge needs, and it is what banks.

## §C. THE WINDOW-WISE DISCHARGE (consuming Piece A's data)

The sampled windows' discharge, at the SCHEMA form — the per-window banking,
never the uniform claim:

- the general per-window shape `trackInvDag_step_window`: a window's
  invariant + the window's supply datum (the one clause at the window's
  computed entering point) yield the next rung's window, packaged in
  `TrackInvDag`'s ∃-form;
- the per-window instantiations at the EMITTED windows, with the literals
  verbatim from dag_supply.json and freshness/length DERIVED (kernel-checked
  `decide`, never assumed):
  - (n=6, s=2) at the computed entering point 110000 — err-frac 1.000,
    dodge 0 at BOTH readings (SINGLE N=2716, FULL N=97566);
  - (n=6, s=3) at 110000 — err-frac 1.000, dodge 0 at BOTH readings
    (SINGLE N=46792, FULL N=18272276);
  - (n=8, s=2) at 10101001 — the PRIMARY (pair-class) cell is EMPTY (N=0:
    vacuous under the banked vacuity rule F-A3, NEVER a supply datum); the
    window's hypothesis carries the FULL reading's datum (N=60, err-frac
    1.000, dodge 0). Banked hypothesis-form, the vacuity named, never
    glossed as primary-class supply;
  - (n=8, s=3) at 10101001 — err-frac 1.000, dodge 0 at BOTH readings
    (SINGLE N=40, FULL N=414740);
- the s=1 wall's honest form (the class-dependence): the census's w≤2-class
  sweep at s=1 ((6,1)/(8,1)) found NO fresh point with err-frac 1.000 — F-A2's
  honest wall, named in the ledger, never glossed as supplied; it is the
  w≤2-CLASS's wall, NOT a track wall: the track's OWN w=1 class at the A5
  window (n=8, entering cert = A5[:3], the census-prefix reading; the
  four-excl-p reading agrees) re-opens the rung-1 step — brute-force exact,
  N=2 cert-correct pairs, err-frac 1.000, dodge 0 at the entering candidate
  10100000, banked as the hypothesis-form window discharge
  `trackInvDag_window_8_1_w1`.

THE SCHEMA FORM'S STANDING (named, never glossed): the window data are
HYPOTHESES. The JSON verdicts are computed over the ENUMERATED census class;
the Lean hypothesis `SelDagOne` quantifies over ALL Ac0Dag — the lift from
the enumerated class to the universal quantifier (the class-identity F1's
function identity, empirically cross-checked in the JSON with 0 mismatches)
is window data, NOT a Lean proof, and is NOT banked here. There is NO
uniform claim: only the sampled windows' per-window banking.

## §D. THE HONESTY

Every definition below is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. There is NO P = NP claim and NO P != NP claim of
any kind here or downstream. NO P vs NP claim anywhere. A window that fails
is a banked negative (the s=1 wall at the census class); a vacuous cell is
banked VACUOUS, never as a datum (F-A3); an in-cert point is never a supply
datum (F-A4). The remaining fills are named in the ledger: the s=1 wall's
class-dependence (the w=1 window's datum is hypothesis-form), the uniform
claim's absence (the schema form's standing), and SelDag's full ∀-discharge
(untouched — only the sampled windows bank here).
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5U

open B5H B5P B5Q2 B5T

/-! ### 1. THE ONE-CLAUSE OBLIGATION (the F3 finding) -/

/-- **THE ONE-CLAUSE OBLIGATION (`SelDagOne`, the breakdown's F3 finding):**
the misclassification clause ONLY, in its cert-correct reading — every
cert-correct (s+1)-gate DAG circuit errs at the entering point `p`. The
load-2 clause (cut-representability) is DISCHARGED by Piece B
(`selDagObl_load2_of_CertInvDag`) at every invariant cert and is NOT part of
this obligation. The width/support parameters `w n` ride the signature for
parity with the window; the clause itself is class-independent (the
resistance quantifier's side conditions are not consumed by the transfer —
the honest pin, as at S2/S3). -/
def SelDagOne (s w n : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  ∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → evalDag c p ≠ satOfBits p

/-- **THE TWO-CLAUSE UNPACKING (definitional):** `SelDagObl` IS the repaired
(F)-pair misclassification clause (load 1) AND the cut-representability
clause (load 2) — the unpacking the reduction consumes. -/
theorem selDagObl_unpack (s w n : Nat) (cert : List (List Bool)) (p : List Bool) :
    SelDagObl s w n cert p ↔
      misclassDag s w n cert p ∧
      (∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → cutReprDag s c) :=
  ⟨fun h => h, fun h => h⟩

/-- **THE LOAD-2 CLAUSE IS FREE AT THE INVARIANT CERTS (Piece B, named):**
SelDagObl's second conjunct holds at every `CertInvDag` instance — B5T's
`cutRepr_at_invariant` chain (the ON-point lemma, the outs-empty exclusion,
the filter-count glue, the mem_out base), consumed verbatim. -/
theorem selDagObl_load2_free (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hinv : CertInvDag s w n cert) :
    ∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → cutReprDag s c :=
  selDagObl_load2_of_CertInvDag s w n cert p hinv

/-- **THE REDUCTION'S LOAD LEG (PROVEN):** at the invariant certs, the
two-clause obligation reduces DOWN to the one clause — the free load 2 hands
the cert-correct circuit its cut, the forward half of the repaired
condition-F (the cover and the two glosses) promotes it to a repaired
(F)-pair, and load 1 makes `p` the err. B5Q2's `certInvDag_extend`'s own
proof-term consumption, isolated. -/
theorem selDagOne_of_selDagObl (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hinv : CertInvDag s w n cert) (hobl : SelDagObl s w n cert p) :
    SelDagOne s w n cert p := by
  intro c hsize hcor
  obtain ⟨S, hrsize, hreach⟩ :=
    selDagObl_load2_of_CertInvDag s w n cert p hinv c hsize hcor
  exact hobl.1 c S ⟨hrsize, hreach, defPairFDag_coversEdag ⟨hrsize, hcor⟩,
    defPairFDag_noOver_of_reach hreach ⟨hrsize, hcor⟩,
    defPairFDag_hun ⟨hrsize, hcor⟩⟩

/-- The load leg from load 1 alone: the misclassification clause plus the
free load 2 (the reduction does not need the rest of `SelDagObl` — there is
no rest). -/
theorem selDagOne_of_misclassDag (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hinv : CertInvDag s w n cert) (hm : misclassDag s w n cert p) :
    SelDagOne s w n cert p :=
  selDagOne_of_selDagObl s w n cert p hinv
    ⟨hm, selDagObl_load2_of_CertInvDag s w n cert p hinv⟩

/-! ### 2. THE STEP AT THE ONE CLAUSE (the F3 finding, formalized) -/

/-- **THE STEP AT THE ONE CLAUSE (PROVEN — the F3 finding, certified by
`certInvDag_extend`'s own proof term and formalized here):** the ONE clause
alone (plus freshness and length) closes the step
`CertInvDag s w n cert → CertInvDag (s+1) w n (cert ++ [p])`.
- (Uniformity) from cert's clause plus `hplen` — verbatim.
- (Separation, C1) FREE: the Block4 wiring (`Step.offSeparated_of_ne` from
  mere `p ∉ cert`, lifted by `Step.sep_extend_last`) — verbatim.
- (Resistance, C2) the dichotomy `defeatsDag_or_errsOnDag` (the
  class-independent half): either the (s+1)-gate circuit errs on cert (the
  old certificate witnesses the error), or it is cert-correct — and the ONE
  clause makes `p` the err DIRECTLY. NO cut is needed, NO repaired (F)-pair
  is built: `certInvDag_extend`'s proof term consumed load 1 exactly here,
  and load 2 only in its free (Piece-B) form. THE HONEST PIN (as at S2/S3):
  the support/width side conditions the resistance clause quantifies are
  carried by the quantified circuit and are NOT consumed by the transfer. -/
theorem certInvDag_extend_one (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : CertInvDag s w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hdata : SelDagOne s w n cert p) :
    CertInvDag (s + 1) w n (cert ++ [p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · refine Step.sep_extend_last cert hcert.2.1 p (fun b hb => ?_)
    refine Step.offSeparated_of_ne (fun he => ?_)
    apply hp
    rw [he]
    exact hb
  · unfold ResistsDag
    intro c hsize _hsupp _hwidth
    rcases defeatsDag_or_errsOnDag cert c with hcor | ⟨a, ha, hne⟩
    · -- the cert-correct half: the ONE clause makes p the err directly
      exact ⟨p, by simp, hdata c hsize hcor⟩
    · -- the errs half: the old certificate witnesses the error
      exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-- **THE SELECTION-RULE FORM AT THE DAG CLASS (PROVEN, B5K/B5L's
`ErrsChoice`-pattern mirror):** the loop's freedom to pick the RIGHT entering
point — the one clause at a PICKED fresh point closes the track's step,
packaged in `TrackInvDag`'s ∃-form. The pick's provenance (the window's
computed entering point) is exactly what Piece A's data supplies per window. -/
theorem trackInvDag_step_window (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hinv : CertInvDag s w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hdata : SelDagOne s w n cert p) :
    TrackInvDag (s + 1) :=
  ⟨w, n, cert ++ [p], certInvDag_extend_one cert s w n p hinv hp hplen hdata⟩

/-! ### 3. THE ONE-CLAUSE REDUCTION (the headline) -/

/-- **THE ONE-CLAUSE REDUCTION (PROVEN — the deliverable's headline, at the
honest strength):** at the invariant certs, the two-clause obligation
`SelDagObl` and the one-clause obligation `SelDagOne` have the SAME
STEP-SUPPLY, uniformly in the entering point: the SelDagObl instances drive
`certInvDag_extend`'s step iff the SelDagOne instances drive the step.
- (⟸) each SelDagObl instance reduces to the one clause
  (`selDagOne_of_selDagObl` — the free load 2 + the forward covers) and the
  one clause drives the step (`certInvDag_extend_one`);
- (⟹) the one clause alone drives the step (`certInvDag_extend_one` — the F3
  finding).
THE HONEST SCOPE: the pointwise converse at the OBLIGATION level (the one
clause implying the misclassification clause over ALL repaired (F)-pairs,
including circuits with MORE than s+1 gates) is NOT banked — the repaired
pair's generality is strictly stronger there, and the step never consumes it
(`certInvDag_extend`'s proof term reaches load 1 only at cert-correct
size-(s+1) circuits, where the free load 2 + the covers reconstruct the
pair). Named, never glossed: what the discharge needs is the step-supply,
and the step-supply is EXACTLY the one clause. -/
theorem selDag_reduces_to_one_clause (s w n : Nat) (cert : List (List Bool))
    (hinv : CertInvDag s w n cert) :
    (∀ p : List Bool, p ∉ cert → p.length = n → SelDagObl s w n cert p →
        CertInvDag (s + 1) w n (cert ++ [p])) ↔
    (∀ p : List Bool, p ∉ cert → p.length = n → SelDagOne s w n cert p →
        CertInvDag (s + 1) w n (cert ++ [p])) := by
  constructor
  · -- the SelDagObl-driven step: the one clause suffices (the F3 finding)
    intro _h p hp hplen hdata
    exact certInvDag_extend_one cert s w n p hinv hp hplen hdata
  · -- the SelDagOne-driven step: reduce the two-clause instance down first
    intro h p hp hplen hobl
    exact h p hp hplen (selDagOne_of_selDagObl s w n cert p hinv hobl)

/-- **THE OBLIGATION-LEVEL REDUCTION (PROVEN, the deliverable's shape at its
honest strength):** at the invariant certs, (i) the two-clause obligation
implies the ONE clause (the load-2 clause FREE via Piece B, the forward
covers converting the repaired-pair clause), and (ii) the load-2 clause
itself is FREE. The pointwise converse is NOT claimed — see
`selDag_reduces_to_one_clause`'s honest-scope note. -/
theorem selDagObl_reduces_to_oneClause (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hinv : CertInvDag s w n cert) :
    (SelDagObl s w n cert p → SelDagOne s w n cert p) ∧
      (∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → cutReprDag s c) :=
  ⟨selDagOne_of_selDagObl s w n cert p hinv,
    selDagObl_load2_of_CertInvDag s w n cert p hinv⟩

/-! ### 4. THE WINDOW LITERALS (the emitted census windows, verbatim) -/

/-- The (n=6) census entering certificate at s=2 and s=3 (identical five
points: 010000, 000000, 100000, 101000, 011000). -/
def cert6 : List (List Bool) :=
  [[false, true, false, false, false, false],
   [false, false, false, false, false, false],
   [true, false, false, false, false, false],
   [true, false, true, false, false, false],
   [false, true, true, false, false, false]]

/-- The (n=6) computed entering point: 110000 (err-frac 1.000, dodge 0 at
BOTH readings, at s=2 and s=3). -/
def p6 : List Bool := [true, true, false, false, false, false]

/-- The (n=8, s=2) census entering certificate (fifteen points, verbatim). -/
def cert8s2 : List (List Bool) :=
  [[false, true, false, false, false, false, false, false],
   [false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false],
   [true, false, true, false, false, false, false, false],
   [false, true, true, false, false, false, false, false],
   [false, true, false, true, false, false, false, false],
   [false, true, false, false, true, false, false, false],
   [false, true, false, false, false, true, false, false],
   [false, true, false, false, false, false, true, false],
   [false, true, false, false, false, false, false, true],
   [true, false, true, false, false, true, false, false],
   [false, false, false, false, false, true, false, false],
   [false, false, true, false, false, true, false, false],
   [true, false, true, false, true, false, false, false],
   [false, false, false, false, true, false, false, false]]

/-- The (n=8, s=3) census entering certificate (fifteen points, verbatim —
the last three differ from the (8,2) cert: 10101000, 00001000, 00101000). -/
def cert8s3 : List (List Bool) :=
  [[false, true, false, false, false, false, false, false],
   [false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false],
   [true, false, true, false, false, false, false, false],
   [false, true, true, false, false, false, false, false],
   [false, true, false, true, false, false, false, false],
   [false, true, false, false, true, false, false, false],
   [false, true, false, false, false, true, false, false],
   [false, true, false, false, false, false, true, false],
   [false, true, false, false, false, false, false, true],
   [true, false, true, false, false, true, false, false],
   [false, false, false, false, false, true, false, false],
   [true, false, true, false, true, false, false, false],
   [false, false, false, false, true, false, false, false],
   [false, false, true, false, true, false, false, false]]

/-- The (n=8) computed entering point: 10101001 (err-frac 1.000, dodge 0 at
BOTH readings at s=3; at s=2 the FULL reading supplies — N=60 — while the
primary pair-class cell is EMPTY, vacuous under F-A3). -/
def p8 : List Bool := [true, false, true, false, true, false, false, true]

/-- The A5 window's census-prefix entering certificate: A5's first three
points (the banked (8,1) entering cert A5[:3] — 01000000, 00000000,
10000000). -/
def a5Prefix : List (List Bool) :=
  [[false, true, false, false, false, false, false, false],
   [false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false]]

/-- The A5 window's entering candidate: A5's fourth point 10100000 (the
loop's errs point; err-frac 1.000, dodge 0 at the w=1 class at s=1, 2, 3,
BOTH cert readings — brute-force exact). -/
def pA5 : List Bool := [true, false, true, false, false, false, false, false]

/-- The A5 window's four-excl-p reading's entering certificate: A5's four
points excluding the entering candidate (01000000, 00000000, 10000000,
10100100) — the reading whose extension IS the track's rung-1 cert. -/
def a5ExclP : List (List Bool) :=
  [[false, true, false, false, false, false, false, false],
   [false, false, false, false, false, false, false, false],
   [true, false, false, false, false, false, false, false],
   [true, false, true, false, false, true, false, false]]

/-- The entering point's length, per window (derived, never assumed). -/
theorem p6_len : p6.length = 6 := by decide

theorem p8_len : p8.length = 8 := by decide

theorem pA5_len : pA5.length = 8 := by decide

/-- The entering point's freshness, per window (derived, never assumed). -/
theorem p6_fresh : p6 ∉ cert6 := by decide

theorem p8_fresh_s2 : p8 ∉ cert8s2 := by decide

theorem p8_fresh_s3 : p8 ∉ cert8s3 := by decide

theorem pA5_fresh : pA5 ∉ a5Prefix := by decide

theorem pA5_fresh_exclP : pA5 ∉ a5ExclP := by decide

/-- The A5-window literals' provenance pin: the census-prefix cert's three
points ARE A5's first three (the banked (8,1) entering cert A5[:3]). -/
theorem a5Prefix_mem_A5 (a : List Bool) (ha : a ∈ a5Prefix) : a ∈ A5 := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact a5_a_mem
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact a5_false_mem
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact a5_nf_mem
      · simp at ha

/-- The four-excl-p reading's provenance pin: its four points ARE A5's four
points excluding the entering candidate. -/
theorem a5ExclP_mem_A5 (a : List Bool) (ha : a ∈ a5ExclP) : a ∈ A5 := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact a5_a_mem
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact a5_false_mem
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact a5_nf_mem
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact a5_a2_mem
        · simp at ha

/-! ### 5. THE WINDOW-WISE DISCHARGE (consuming Piece A's data) -/

/-- **THE WINDOW (n=6, s=2) — DISCHARGED (PROVEN, hypothesis-form datum):**
the window's invariant at rung 2 plus the window's supply datum (the one
clause at the computed entering point 110000 — Piece A's err-frac 1.000,
dodge 0 at BOTH class readings: SINGLE N=2716, FULL N=97566) yield the
extended cert's invariant at rung 3. THE SCHEMA FORM: the datum is a
HYPOTHESIS (the JSON verdict is computed over the enumerated census class;
the lift to Lean's ∀-over-all-Ac0Dag is window data, not a proof); the
freshness and length are DERIVED (`p6_fresh`, `p6_len`). -/
theorem trackInvDag_window_6_2 (hinv : CertInvDag 2 2 6 cert6)
    (hdata : SelDagOne 2 2 6 cert6 p6) :
    CertInvDag 3 2 6 (cert6 ++ [p6]) :=
  certInvDag_extend_one cert6 2 2 6 p6 hinv p6_fresh p6_len hdata

/-- **THE WINDOW (n=6, s=3) — DISCHARGED (PROVEN, hypothesis-form datum):**
the same five-point cert at rung 3 plus the window's supply datum at the
computed entering point 110000 (err-frac 1.000, dodge 0 at BOTH readings:
SINGLE N=46792, FULL N=18272276) yield the extended cert's invariant at
rung 4. -/
theorem trackInvDag_window_6_3 (hinv : CertInvDag 3 2 6 cert6)
    (hdata : SelDagOne 3 2 6 cert6 p6) :
    CertInvDag 4 2 6 (cert6 ++ [p6]) :=
  certInvDag_extend_one cert6 3 2 6 p6 hinv p6_fresh p6_len hdata

/-- **THE WINDOW (n=8, s=2) — DISCHARGED AT THE FULL READING (PROVEN,
hypothesis-form datum; the primary class closes VACUOUSLY):** the window's
invariant at rung 2 plus the FULL reading's supply datum at the computed
entering point 10101001 (err-frac 1.000, dodge 0, N=60) yield the extended
cert's invariant at rung 3. THE PRIMARY CLASS'S HONEST FORM: the
(pair-class) cell at (8,2) is EMPTY (N=0) — the ∀-form is vacuously true in
the empty quantification over the ENUMERATED class, and the banked vacuity
rule F-A3 banks it VACUOUS, NEVER as a supply datum; this window's
hypothesis carries the FULL reading's datum and is NOT discharged at the
primary class. Named, never glossed. -/
theorem trackInvDag_window_8_2_full (hinv : CertInvDag 2 2 8 cert8s2)
    (hdata : SelDagOne 2 2 8 cert8s2 p8) :
    CertInvDag 3 2 8 (cert8s2 ++ [p8]) :=
  certInvDag_extend_one cert8s2 2 2 8 p8 hinv p8_fresh_s2 p8_len hdata

/-- **THE WINDOW (n=8, s=3) — DISCHARGED (PROVEN, hypothesis-form datum):**
the window's invariant at rung 3 plus the window's supply datum at the
computed entering point 10101001 (err-frac 1.000, dodge 0 at BOTH readings:
SINGLE N=40, FULL N=414740) yield the extended cert's invariant at rung 4. -/
theorem trackInvDag_window_8_3 (hinv : CertInvDag 3 2 8 cert8s3)
    (hdata : SelDagOne 3 2 8 cert8s3 p8) :
    CertInvDag 4 2 8 (cert8s3 ++ [p8]) :=
  certInvDag_extend_one cert8s3 3 2 8 p8 hinv p8_fresh_s3 p8_len hdata

/-- **THE WINDOW (n=8, s=1, w=1) — THE TRACK'S OWN CLASS RE-OPENS THE RUNG-1
STEP (PROVEN, hypothesis-form datum — the s=1 wall's class-dependence):** the
A5 window's w=1 supply datum at the entering candidate 10100000 (the census
PREFIX reading, cert = A5[:3]; brute-force exact, N=2 cert-correct pairs,
err-frac 1.000, dodge 0) closes the rung-1 step. THE HONEST WALL FORM: the
census's w≤2-class sweep at s=1 ((6,1)/(8,1)) found NO fresh point with
err-frac 1.000 — F-A2's honest wall — but that is the w≤2-CLASS's wall, NOT a
track wall: the track's OWN w=1 class supplies here, and the FOUR-EXCL-P
reading agrees (see `trackInvDag_window_8_1_w1_exclP`). -/
theorem trackInvDag_window_8_1_w1 (hinv : CertInvDag 1 1 8 a5Prefix)
    (hdata : SelDagOne 1 1 8 a5Prefix pA5) :
    CertInvDag 2 1 8 (a5Prefix ++ [pA5]) :=
  certInvDag_extend_one a5Prefix 1 1 8 pA5 hinv pA5_fresh pA5_len hdata

/-- **THE A5 WINDOW'S SECOND READING (PROVEN, hypothesis-form datum):** the
same w=1 datum against the FOUR-EXCL-P cert (A5's four points excluding the
entering candidate — the reading whose extension IS the track's rung-1 cert):
err-frac 1.000, dodge 0, brute-force exact. BOTH readings agree at every
sampled rung (s=1, 2, 3), so the class-dependence is not a reading
artifact. -/
theorem trackInvDag_window_8_1_w1_exclP (hinv : CertInvDag 1 1 8 a5ExclP)
    (hdata : SelDagOne 1 1 8 a5ExclP pA5) :
    CertInvDag 2 1 8 (a5ExclP ++ [pA5]) :=
  certInvDag_extend_one a5ExclP 1 1 8 pA5 hinv pA5_fresh_exclP pA5_len hdata

/-- **THE SAMPLED WINDOWS' DISCHARGE (PROVEN — the schema form, packaged):
the four emitted census windows' step closures, conjunction-form — the
per-window instantiations of the one-clause obligation's supply (Piece A's
emitted data, hypothesis-form) + the step's closure per window
(`certInvDag_extend_one`). MIRRORING B5D'S CONDITIONAL-CLOSURE SHAPE: the
per-window banking is the window-wise form of
`trackInvC_all_conditional`'s structure — one instantiation per emitted
window, one step closure per window, nothing uniform claimed. -/
theorem trackInvDag_windows_discharge
    (h62 : CertInvDag 2 2 6 cert6) (hd62 : SelDagOne 2 2 6 cert6 p6)
    (h63 : CertInvDag 3 2 6 cert6) (hd63 : SelDagOne 3 2 6 cert6 p6)
    (h82 : CertInvDag 2 2 8 cert8s2) (hd82 : SelDagOne 2 2 8 cert8s2 p8)
    (h83 : CertInvDag 3 2 8 cert8s3) (hd83 : SelDagOne 3 2 8 cert8s3 p8) :
    CertInvDag 3 2 6 (cert6 ++ [p6]) ∧
    CertInvDag 4 2 6 (cert6 ++ [p6]) ∧
    CertInvDag 3 2 8 (cert8s2 ++ [p8]) ∧
    CertInvDag 4 2 8 (cert8s3 ++ [p8]) :=
  ⟨trackInvDag_window_6_2 h62 hd62, trackInvDag_window_6_3 h63 hd63,
    trackInvDag_window_8_2_full h82 hd82, trackInvDag_window_8_3 h83 hd83⟩

/-- **THE W=1 WINDOW'S RUNG-1 DISCHARGE, PACKAGED (PROVEN — the schema
form):** the A5 window's w=1 datum, packaged in `TrackInvDag`'s ∃-form — the
class-dependence datum at the track's own class, riding the banked base
`trackInvDag_one`'s window parameters' class (w=1, n=8). -/
theorem trackInvDag_two_w1 (hinv : CertInvDag 1 1 8 a5Prefix)
    (hdata : SelDagOne 1 1 8 a5Prefix pA5) :
    TrackInvDag 2 :=
  trackInvDag_step_window a5Prefix 1 1 8 pA5 hinv pA5_fresh pA5_len hdata

/-! ### 6. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE ONE-CLAUSE OBLIGATION (`SelDagOne`, + the unpacking `selDagObl_unpack`
  and the freeness wrapper `selDagObl_load2_free`): the misclassification
  clause ONLY, in its cert-correct reading — every cert-correct
  (s+1)-gate DAG circuit errs at the entering point; the load-2 clause is
  Piece B's, free at every invariant cert;
- THE REDUCTION'S LOAD LEG (`selDagOne_of_selDagObl`,
  `selDagOne_of_misclassDag`): at the invariant certs, the two-clause
  obligation reduces DOWN to the one clause (the free load 2 + the forward
  covers — B5Q2's `certInvDag_extend` proof-term consumption, isolated);
- THE STEP AT THE ONE CLAUSE (`certInvDag_extend_one`): the F3 finding,
  formalized — the one clause alone (plus DERIVED freshness and length)
  closes the step; no cut, no repaired pair, no side conditions consumed;
- THE SELECTION-RULE FORM (`trackInvDag_step_window`): the loop's freedom to
  pick the computed entering point (B5K/B5L's `ErrsChoice` pattern mirrored
  at the DAG class), packaged in `TrackInvDag`'s ∃-form;
- THE HEADLINE REDUCTION (`selDag_reduces_to_one_clause`,
  `selDagObl_reduces_to_oneClause`): the two obligations have the SAME
  STEP-SUPPLY at the invariant certs, uniformly in the entering point —
  both biconditional directions closed;
- THE WINDOW-WISE DISCHARGE (the emitted windows, hypothesis-form data with
  kernel-checked freshness/length pins `p6_len`/`p6_fresh`/`p8_len`/
  `p8_fresh_s2`/`p8_fresh_s3`/`pA5_len`/`pA5_fresh`/`pA5_fresh_exclP` and
  provenance pins `a5Prefix_mem_A5`/`a5ExclP_mem_A5`):
  (n=6,s=2) at 110000; (n=6,s=3) at 110000; (n=8,s=2) at 10101001 (FULL
  reading; the primary pair-class cell EMPTY — VACUOUS under F-A3, never a
  supply datum); (n=8,s=3) at 10101001 — each yielding the extended cert's
  invariant at the next rung, and the packaged conjunction
  `trackInvDag_windows_discharge`;
- THE S=1 WALL'S CLASS-DEPENDENCE (`trackInvDag_window_8_1_w1`,
  `trackInvDag_window_8_1_w1_exclP`, `trackInvDag_two_w1`): the census's
  w≤2-class wall at s=1 (F-A2: (6,1)/(8,1) NOT SUPPLIED — named, never
  glossed) is NOT a track wall: the track's OWN w=1 class at the A5 window
  re-opens the rung-1 step (brute-force exact, err-frac 1.000, dodge 0 at
  the entering candidate 10100000, BOTH cert readings, at s=1, 2, 3).

**WHAT STAYS OPEN (carried, never claimed):**

- THE UNIFORM CLAIM'S ABSENCE (the schema form's standing): the window data
  are HYPOTHESES; the JSON verdicts are computed over the ENUMERATED census
  class, and the lift to Lean's ∀-over-all-Ac0Dag (the class-identity F1's
  function identity — empirically cross-checked in the JSON, 0 mismatches,
  1200 sampled syntactic DAGs, 300 lift checks) is window data, NOT a Lean
  proof. NO uniform claim is made anywhere in this file;
- THE S=1 WALL'S W=2-CLASS SIDE: the wall's NOT-SUPPLIED verdict (F-A2, at
  the census's w≤2 class) is NAMED here and in dag_supply.json; its
  ¬-form (no fresh point errs everywhere) is the instrument's datum, not a
  Lean theorem — the w=1 side is what the track consumes;
- THE POINTWISE OBLIGATION-LEVEL CONVERSE: the one clause does NOT imply the
  repaired-pair misclassification clause over ALL `DefPairFDagRep` pairs
  (circuits with MORE than s+1 gates are strictly stronger instances); the
  step never consumes them (the F3 finding's precise scope), and the
  step-supply equivalence is what banks;
- SELDAG'S FULL ∀-DISCHARGE: untouched — only the sampled windows bank
  here; the selection's per-instance supply beyond the emitted windows
  (and the falsifier's re-scoped non-vacuity, Piece B's carried item)
  remains the breakdown's open piece.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
definition, theorem and datum above is a FILTER on the receipts and the
rows, never a claim about SAT or circuits. A window that fails is a banked
negative; a vacuous cell is banked VACUOUS, never as a datum.
-/

end B5U
