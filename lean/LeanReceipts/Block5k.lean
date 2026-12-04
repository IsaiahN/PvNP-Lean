import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5f
import LeanReceipts.Block5j
import Mathlib.Tactic

/-!
# B5K — Q1b: THE MISCLASSIFICATION OBLIGATION'S DATA-SUPPLY QUESTION
(the WATSON-separated question; the narrowing-vs-verdict discipline applies)

Block5j's constructive selection delivers the entering point `p = firstErr`
(computed, freshness + length DERIVED) and names the misclassification half as
the data obligation `MisclassAt cert s n cover` (= `certInvAC0_extend`'s `hF`
load at `p`, pinned by `Iff.rfl`). THE QUESTION: does the available
data/structure SUPPLY `MisclassAt` at the computed errs point? THE ANSWER
BANKED HERE (the honest analysis, then the kernel-checked forms):

**(a) THE TRAJECTORY'S HAMMING-1 SIGNATURE — CANNOT SUPPLY IT.** The
local-growth structure says nothing about the pairs: `p` being Hamming-1 from
a cert point `a` means `p` differs from `a` at ONE bit; the (F)-pairs' truth
tables at a non-cert point are unconstrained by that alone. BANKED AS A
KERNEL-CHECKED NEGATIVE at the probe instance (§4): the probe's entering
point IS Hamming-1 from the probe certificate's single ON point
(`probe_hamming1`: the differing-bit list is exactly `[1]`), and
`MisclassAt` STILL FAILS there (`probe_misclass_false`). The naive hope is
falsified, not argued away.

**(b) THE COVER'S STRUCTURE — CANNOT SUPPLY IT.** The errs point `p` errs THE
COVER; `MisclassAt` quantifies over ALL (F)-pairs `(g, rest)`. The pair's err
at `p` is decided by the PAIR'S OWN values at `p`
(`pairErrsAt_iff`: the exact case split — over-prediction when `satOfBits p
= false` and either half fires; a miss when `satOfBits p = true` and both
halves refuse). The cover's value at `p` appears NOWHERE in that split: the
over-prediction lemma `over_pred_pair_errs` carries the cover's err as an
INERT hypothesis and needs the pair's own firing. And the pair's values at
`p` are unconstrained by the pair's defeats clause (which binds the pair only
ON cert, and `p ∉ cert` — freshness is derived, `errs_not_in_cert`).
BANKED AS A KERNEL-CHECKED NEGATIVE at the probe instance (§4): the probe
cover errs at its first err (by over-prediction, `probeCover_errs`), the
probe pair is an honest (F)-pair (`probeCover_pair_defeats`), and the pair is
CORRECT at the first err (`probe_misclass_false`). Also read off the
definition: the current cover is NOT among the pairs' rests on the nose — a
rest is consumed only through a pair DEFEATING cert, and the cover's errs at
`p` constrains no cert-defeating circuit's value at `p`.

**(c) THE PER-PAIR DATA FORM — CLOSED AS A SOURCE (Block5j's named
non-reversal, carried).** B5I's `PairwiseDataS2` → `batchF3_of_pairwiseData`
supplies the batch (F)-condition with the erring point VARYING per pair; it
cannot assemble the one-point `MisclassAt` at the computed errs point — the
gap SURVIVES the batch escape (B5J's ledger). No new work; named here.

**(d) THE DIRECT CONSTRUCTION (the loop's freedom) — A REAL DATA QUESTION,
ANSWERED NO AT THE PROBE.** The loop's freedom: ANY errs point works for the
freshness half; the misclassification needs the RIGHT errs point. The honest
form is the ∃-datum `ErrsChoice` (§2): `∃ p ∈ errsSet(cover), p ∉ cert ∧
MisclassAtPoint p`. Banked: (i) the bridge `errsChoice_of_misclassAt` —
`MisclassAt` at the computed point implies `ErrsChoice` (the errs point
itself witnesses; so `ErrsChoice` is the WEAKER datum — the loop's remaining
freedom, made precise); (ii) the selection rule `trackInvAC0_step_errsChoice`
— `ErrsChoice` closes the loop's step (the loop may pick ANY errs point,
freshness automatic from the cover's correctness); (iii) THE VERDICT AT THE
PROBE: `probe_errsChoice_false` — at the probe instance NO errs point
misclassifies every (F)-pair, and more: NO fresh length-8 point at all does
(`probe_misclassAtPoint_nowhere`), so the selection obligation's instance is
FALSE at a certificate genuinely carrying `CertInvAC0` (`probeCert_inv`) —
`probe_selAC0_instance_false`. (THE LENGTH-8 RESTRICTION IS THE HONEST
SCOPE: the selection obligation's points have `p.length = n`, and the
errs-filter only carries length-`n` points — a shorter point that getD-agrees
with the ON cert point everywhere can still satisfy `MisclassAtPoint`, but it
is outside both the errs filter and the selection obligation's shape; named,
not papered over.) The errs-set ∩ pair-misclassification-points question
(`pairErrsIntersection`, §3) is DECIDABLE at the toy scale and falsified at
the probe; at the s2 rows' rungs it is the instrument's check (a python
enumeration of the (F)-pairs at the toy window — the underapprox caveat:
pairs found at support ≤ w are genuine Lean (F)-pairs, so a NO verdict is
genuine; a YES verdict is window-relative).

THE NARROWING-vs-VERDICT DISCIPLINE, HONORED: the analysis narrows; the
ground (the rows' intersection check + the kernel) decides. What banks here
are (i) the pair-err case split (the pair's OWN values decide), (ii) the two
clean-case sufficient data forms (about the pairs, never the cover), (iii)
the ∃-datum `ErrsChoice` with both bridges and the closed step, and (iv) the
probe: a kernel-checked banked NEGATIVE killing sources (a), (b) and (d) AT
THE PROBE INSTANCE — a toy-and-filter datum, never a claim about SAT or
circuits at scale.

**There is NO P = NP claim and NO P != NP claim of any kind here or
downstream. NO P vs NP claim anywhere.** Every definition is a FILTER on the
receipts, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

set_option maxHeartbeats 100000000

namespace B5K

open B5F B5J

/-! ### 0. THE PER-POINT MISCLASSIFICATION (the datum, defined first) -/

/-- **THE PER-POINT MISCLASSIFICATION** — `MisclassAt` at an arbitrary point
`p` (at `p := firstErr n cover` this is EXACTLY `B5J.MisclassAt` — the pin
`misclassAt_iff_point` below is `Iff.rfl`). -/
def MisclassAtPoint (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    evalRich (pairCirc g rest) p ≠ satOfBits p

/-- The packaging pin: `B5J.MisclassAt` IS `MisclassAtPoint` at the computed
errs point (definitional). -/
theorem misclassAt_iff_point (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich) :
    B5J.MisclassAt cert s n cover ↔ MisclassAtPoint cert s (firstErr n cover) :=
  Iff.rfl

/-! ### 1. THE PAIR'S ERR AT A POINT: the pair's OWN values decide -/

/-- **THE PAIR-ERR CASE SPLIT (PROVEN):** the (F)-pair circuit `g :::: rest`
errs at `p` EXACTLY in the two clean cases — over-prediction (`satOfBits p
= false` and the head gate OR the rest fires at `p`) or a miss
(`satOfBits p = true` and BOTH halves refuse at `p`). The cover's value at
`p` appears nowhere: the pair's err is decided by the pair's own values. -/
theorem pairErrsAt_iff (g : MidRich) (rest : Ac0Rich) (p : List Bool) :
    evalRich (pairCirc g rest) p ≠ satOfBits p ↔
      (satOfBits p = false ∧ (midEvalR g p = true ∨ evalRich rest p = true)) ∨
      (satOfBits p = true ∧ midEvalR g p = false ∧ evalRich rest p = false) := by
  rw [evalRich_pairCirc]
  cases hs : satOfBits p <;> cases hg : midEvalR g p <;> cases hr : evalRich rest p <;>
    simp [hs, hg, hr]

/-- The over-prediction err (the cover's clean case, cover form). -/
theorem overPred_errs {c : Ac0Rich} {p : List Bool}
    (hT : evalRich c p = true) (hoff : satOfBits p = false) :
    evalRich c p ≠ satOfBits p := by
  rw [hoff, hT]
  exact fun h => Bool.noConfusion h

/-- **THE OVER-PREDICTION LEMMA, THE HONEST FORM (PROVEN):** the cover's
over-prediction at `p` (the cover's value `true` over a FALSE label) is
carried as an INERT hypothesis — it contributes NOTHING to the pair's err:
the pair errs at `p` exactly when the PAIR'S OWN value is `true` over the
FALSE label. This is the precise sense in which the cover's errs at the
computed errs point fails to supply the per-pair misclassification. -/
theorem over_pred_pair_errs {_c : Ac0Rich} {g : MidRich} {rest : Ac0Rich}
    {p : List Bool}
    (_hcoverT : evalRich _c p = true) (hoff : satOfBits p = false)
    (hpairT : evalRich (pairCirc g rest) p = true) :
    evalRich (pairCirc g rest) p ≠ satOfBits p := by
  rw [hoff, hpairT]
  exact fun h => Bool.noConfusion h

/-- The pair's value is `true` when the head gate fires. -/
theorem pairOver_of_gate {g : MidRich} {rest : Ac0Rich} {p : List Bool}
    (hg : midEvalR g p = true) : evalRich (pairCirc g rest) p = true := by
  rw [evalRich_pairCirc, hg]
  rfl

/-- The pair's value is `true` when the rest fires. -/
theorem pairOver_of_rest {g : MidRich} {rest : Ac0Rich} {p : List Bool}
    (hr : evalRich rest p = true) : evalRich (pairCirc g rest) p = true := by
  rw [evalRich_pairCirc, hr]
  cases hx : midEvalR g p <;> rfl

/-- The miss err (the pair refuses where the label is TRUE). -/
theorem pairMiss_errs {g : MidRich} {rest : Ac0Rich} {p : List Bool}
    (hT : satOfBits p = true) (hg : midEvalR g p = false)
    (hr : evalRich rest p = false) :
    evalRich (pairCirc g rest) p ≠ satOfBits p := by
  rw [evalRich_pairCirc, hg, hr, hT]
  exact fun h => Bool.noConfusion h

/-- The pair CORRECT at a FALSE point when both halves refuse. -/
theorem pairCorrect_at {g : MidRich} {rest : Ac0Rich} {p : List Bool}
    (hoff : satOfBits p = false) (hg : midEvalR g p = false)
    (hr : evalRich rest p = false) :
    evalRich (pairCirc g rest) p = satOfBits p := by
  rw [evalRich_pairCirc, hg, hr, hoff]
  rfl

/-- **THE CLEAN CASE, ASSEMBLED (PROVEN):** at a FALSE-labeled point, if
EVERY (F)-pair over-predicts at `p` (the head gate or the rest fires), the
per-point misclassification holds. This sufficient datum speaks about the
PAIRS' values — never about the cover. -/
theorem misclassAtPoint_overpred_case (cert : List (List Bool)) (s : Nat)
    (p : List Bool) (hoff : satOfBits p = false)
    (h : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → midEvalR g p = true ∨ evalRich rest p = true) :
    MisclassAtPoint cert s p := by
  intro g rest hs hpf
  rcases h g rest hs hpf with hg | hr
  · exact over_pred_pair_errs (pairOver_of_gate (rest := rest) hg) hoff
      (pairOver_of_gate (rest := rest) hg)
  · exact over_pred_pair_errs (pairOver_of_rest (g := g) hr) hoff
      (pairOver_of_rest (g := g) hr)

/-- **THE MISS CASE, ASSEMBLED (PROVEN):** at a TRUE-labeled point, if EVERY
(F)-pair misses at `p` (both halves refuse), the per-point misclassification
holds — again a datum about the pairs' own values. -/
theorem misclassAtPoint_miss_case (cert : List (List Bool)) (s : Nat)
    (p : List Bool) (hT : satOfBits p = true)
    (h : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → midEvalR g p = false ∧ evalRich rest p = false) :
    MisclassAtPoint cert s p := by
  intro g rest hs hpf
  obtain ⟨hg, hr⟩ := h g rest hs hpf
  exact pairMiss_errs hT hg hr

/-! ### 2. THE ∃-DATUM: the loop's freedom made precise (`ErrsChoice`) -/

/-- **THE ERRS-SET ∃-DATUM (the loop's freedom, the honest (d)-form):** SOME
errs point of the cover is fresh AND misclassifies every (F)-pair. This is
the form the loop's remaining freedom takes: the freshness half holds at
EVERY errs point (derived, given the cover's correctness on cert); the
misclassification needs the RIGHT errs point — if one exists. -/
def ErrsChoice (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich) : Prop :=
  ∃ p ∈ errsFilter n cover, p ∉ cert ∧ MisclassAtPoint cert s p

/-- Errs-filter membership from an errs index. -/
theorem mem_errsFilter_of_errIdx {n : Nat} {cover : Ac0Rich} {k : Nat}
    (hk : k ∈ errsIdx n cover) : bitsOf n k ∈ errsFilter n cover :=
  List.mem_map.mpr ⟨k, hk, rfl⟩

/-- **THE FIRST ERR IS IN THE ERRS FILTER (PROVEN):** at a nonempty errs
index list, the computed first err is a member of the errs filter — the
witness lives in the errs-set it was computed from. -/
theorem firstErr_mem_errsFilter (n : Nat) (cover : Ac0Rich)
    (hne : errsIdx n cover ≠ []) : firstErr n cover ∈ errsFilter n cover := by
  unfold firstErr
  exact mem_errsFilter_of_errIdx (firstErrIdx_mem n cover hne)

/-- Errs-filter membership forces length `n` (the filter runs over
`inputsList n`). -/
theorem errsFilter_mem_len {n : Nat} {cover : Ac0Rich} {p : List Bool}
    (hp : p ∈ errsFilter n cover) : p.length = n := by
  rw [errsFilter_eq_filter] at hp
  exact inputsList_uniform n p (List.mem_filter.mp hp).1

/-- Errs-filter membership forces the errs (the point errs the cover). -/
theorem errsFilter_mem_err {n : Nat} {cover : Ac0Rich} {p : List Bool}
    (hp : p ∈ errsFilter n cover) : evalRich cover p ≠ satOfBits p := by
  rw [errsFilter_eq_filter] at hp
  obtain ⟨_, hb⟩ := List.mem_filter.mp hp
  exact bool_bne hb

/-- Errs-filter membership from the errs + the length (the converse half). -/
theorem errsFilter_mem_of_err {n : Nat} {cover : Ac0Rich} {p : List Bool}
    (hplen : p.length = n) (herr : evalRich cover p ≠ satOfBits p) :
    p ∈ errsFilter n cover := by
  rw [errsFilter_eq_filter]
  refine List.mem_filter.mpr ⟨mem_inputsList n p hplen, ?_⟩
  show (!(evalRich cover p == satOfBits p)) = true
  exact bool_bne_true herr

/-- **THE BRIDGE THAT RUNS (PROVEN):** `MisclassAt` at the computed errs
point + the constructive data (cover correct on cert; errs-set nonempty)
imply the ∃-datum — the errs point ITSELF witnesses `ErrsChoice`. So
`ErrsChoice` is the WEAKER datum: the loop's freedom to move off
`firstErr` is real slack, and this theorem is its precise form. -/
theorem errsChoice_of_misclassAt (cert : List (List Bool)) (s n : Nat)
    (cover : Ac0Rich)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a)
    (hF : B5J.MisclassAt cert s n cover) : ErrsChoice cert s n cover := by
  obtain ⟨a, halen, herr⟩ := hnonempty
  have hba : bitsOf n (valOf a) = a := by rw [← halen]; exact bitsOf_valOf a
  have herr' : evalRich cover (bitsOf n (valOf a)) ≠ satOfBits (bitsOf n (valOf a)) := by
    rw [hba]
    exact herr
  have hne : errsIdx n cover ≠ [] :=
    errsIdx_nonempty_of_err n cover (valOf a)
      (by rw [← halen]; exact valOf_lt a) herr'
  refine ⟨firstErr n cover, firstErr_mem_errsFilter n cover hne, ?_, hF⟩
  exact errs_not_in_cert hcorrect (firstErr_errs n cover ⟨a, halen, herr⟩)

/-- **THE SELECTION RULE (PROVEN):** the ∃-datum closes the S2 selection
obligation's instance — the loop may pick ANY errs point satisfying it;
freshness is DERIVED at every errs point from the cover's correctness on
cert (never assumed), length comes from the enumeration. THE HONEST NOTE:
the errs-set membership is the loop's routing constraint and is carried in
`ErrsChoice`; the STEP itself (`certInvAC0_extend`) consumes only freshness
+ length + the per-point misclassification — the errs clause is inert for
the step's wiring but load-bearing for the loop's bookkeeping. -/
theorem step_of_errsChoice (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (_hcert : B5F.CertInvAC0 s w n cert) (hchoice : ErrsChoice cert s n cover) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ MisclassAtPoint cert s p := by
  obtain ⟨p, hpIn, hfresh, hpt⟩ := hchoice
  exact ⟨p, hfresh, errsFilter_mem_len hpIn, hpt⟩

/-- The selection rule in `TrackInvAC0`'s own terms: one step of the loop,
closed from the ∃-datum — the route's remaining freedom, exactly. -/
theorem trackInvAC0_step_errsChoice (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich)
    (hcert : B5F.CertInvAC0 s w n cert) (hchoice : ErrsChoice cert s n cover) :
    TrackInvAC0 (s + 1) := by
  obtain ⟨p, hfresh, hplen, hpt⟩ := step_of_errsChoice cert s w n cover hcert hchoice
  exact ⟨w, n, cert ++ [p], certInvAC0_extend cert s w n p hcert hfresh hplen hpt⟩

/-! ### 3. THE ERRS-SET INTERSECTION QUESTION (the decidable check, stated) -/

/-- **THE ERRS-SET INTERSECTION QUESTION (stated; decidable at the toy
scale):** does the cover's errs-set contain a point where EVERY (F)-pair
errs? Formally: some length-`n` point errs the cover AND misclassifies every
(F)-pair. (The freshness half is automatic at errs points given the cover's
correctness on cert — `pairErrsIntersection_fresh` below.) This is the
instrument's check: at the s2 rows' rungs, enumerate the (F)-pairs at the
toy window and intersect their err-points with the cover's errs-set. -/
def pairErrsIntersection (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich) :
    Prop :=
  ∃ p : List Bool, p.length = n ∧ evalRich cover p ≠ satOfBits p ∧
    MisclassAtPoint cert s p

/-- At errs points the freshness half is automatic (derived from the cover's
correctness on cert). -/
theorem pairErrsIntersection_fresh {cert : List (List Bool)} {cover : Ac0Rich}
    {p : List Bool}
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (herr : evalRich cover p ≠ satOfBits p) : p ∉ cert :=
  errs_not_in_cert hcorrect herr

/-- **THE TWO FORMS AGREE (PROVEN, given the cover's correctness on cert):**
the ∃-datum `ErrsChoice` IS the errs-set intersection question — an errs
point is in the filter exactly when it has length `n` and errs the cover,
and its freshness is derived. -/
theorem errsChoice_iff_pairErrsIntersection (cert : List (List Bool)) (s n : Nat)
    (cover : Ac0Rich)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a) :
    ErrsChoice cert s n cover ↔ pairErrsIntersection cert s n cover := by
  constructor
  · rintro ⟨p, hpIn, hfresh, hpt⟩
    exact ⟨p, errsFilter_mem_len hpIn, errsFilter_mem_err hpIn, hpt⟩
  · rintro ⟨p, hplen, herr, hpt⟩
    exact ⟨p, errsFilter_mem_of_err hplen herr,
      pairErrsIntersection_fresh hcorrect herr, hpt⟩

/-! ### 4. THE PROBE: the toy instance that answers the question NO

The probe (n = 8, s = 0): the certificate `probeCert = [probeA]` (the single
ON point `a = 01000000`, A5's head, `a5_head_on`); the cover `probeCover` =
the CONSTANT-TRUE gate (correct on cert, errs on every FALSE-labeled
point); the (F)-pair `(diffGate1 1, probeRest0)` — the singleton-wire gate
firing iff bit 1 is TRUE (it fires on `a`, so the pair defeats cert), with
the empty rest. THE VERDICTS (all kernel-checked):
- `probeCover_errs`: the cover errs at the computed first err (over-
  prediction: TRUE over a FALSE label);
- `probe_misclass_false`: `MisclassAt` FAILS at the computed errs point —
  the probe pair is CORRECT there (both halves refuse over the FALSE
  label) — sources (a)+(b) die as suppliers;
- `probe_hamming1`: the computed first err is Hamming-1 from `probeA` (the
  differing-bit list is exactly `[1]`) — so (a)'s naive hope is falsified
  ON its own hypothesis;
- `probe_errsChoice_false`: NO errs point misclassifies every (F)-pair —
  the (d)-form is answered NO at the probe;
- `probe_misclassAtPoint_nowhere` / `probe_selAC0_instance_false`: NO fresh
  length-8 point at all misclassifies every (F)-pair, so the S2 selection
  obligation's instance is FALSE at a certificate genuinely carrying
  `CertInvAC0 0 1 8 probeCert` (`probeCert_inv`) — the probe's step is
  blocked outright, a banked negative at the toy scale. -/

/-- The probe's ON point: `a = 01000000` (A5's head; `a5_head_on`). -/
def probeA : List Bool := false :: true :: List.replicate 6 false

/-- The probe certificate: the single ON point. -/
def probeCert : List (List Bool) := [probeA]

/-- The probe cover: the CONSTANT-TRUE gate — correct on the ON cert, errs
on every FALSE-labeled point (the over-prediction err shape). -/
def probeGateT : MidRich := MidRich.mk [] [true] (by norm_num) (by simp)

def probeCover : Ac0Rich := Ac0Rich.mk [probeGateT]

/-- The probe's empty rest (the s = 0 rest). -/
def probeRest0 : Ac0Rich := Ac0Rich.mk []

/-- The probe's singleton-wire gate over wire `i` firing iff bit `i` is
FALSE (the tt `[true, false]`). -/
def diffGate0 (i : Nat) : MidRich := MidRich.mk [i] [true, false] (by norm_num) (by simp)

/-- The probe's singleton-wire gate over wire `i` firing iff bit `i` is
TRUE (the tt `[false, true]`). -/
def diffGate1 (i : Nat) : MidRich := MidRich.mk [i] [false, true] (by norm_num) (by simp)

theorem probeA_len : probeA.length = 8 := rfl

theorem probeA_bit1 : probeA.getD 1 false = true := rfl

theorem probeA_on : satOfBits probeA = true := a5_head_on

theorem probeA_mem : probeA ∈ probeCert := List.mem_singleton.mpr rfl

theorem probeCert_uniform : ∀ x ∈ probeCert, x.length = 8 := by
  intro x hx
  simp only [probeCert, List.mem_singleton] at hx
  subst hx
  exact probeA_len

/-- The single-wire pattern index: one wire, the row is the bit itself. -/
theorem patIdx_single (i : Nat) (x : List Bool) :
    patIdx [i] x = if x.getD i false then 1 else 0 := by
  show (if x.getD i false then 1 else 0) * 2 ^ ([] : List Nat).length
      + patIdx [] x = if x.getD i false then 1 else 0
  cases hb : x.getD i false <;> simp [patIdx] <;> rfl

/-- The FALSE-keyed singleton gate fires iff the bit is FALSE. -/
theorem midEvalR_diffGate0 (i : Nat) (x : List Bool) :
    midEvalR (diffGate0 i) x = !(x.getD i false) := by
  unfold diffGate0 midEvalR
  rw [patIdx_single i x]
  cases hb : x.getD i false <;> simp [hb]

/-- The TRUE-keyed singleton gate fires iff the bit is TRUE. -/
theorem midEvalR_diffGate1 (i : Nat) (x : List Bool) :
    midEvalR (diffGate1 i) x = (x.getD i false) := by
  unfold diffGate1 midEvalR
  rw [patIdx_single i x]
  cases hb : x.getD i false <;> simp [hb]

/-- The constant-TRUE gate fires everywhere. -/
theorem midEvalR_probeGateT (x : List Bool) : midEvalR probeGateT x = true := rfl

/-- The probe cover's evaluation: constant TRUE. -/
theorem evalRich_probeCover (x : List Bool) : evalRich probeCover x = true := rfl

theorem evalRich_probeRest0 (x : List Bool) : evalRich probeRest0 x = false := rfl

theorem sat_zero8 : satOfBits (List.replicate 8 false) = false := by decide

theorem bitsOf8_0 : bitsOf 8 0 = List.replicate 8 false := by decide

theorem rep8_bit1 : (List.replicate 8 false).getD 1 false = false := rfl

/-- The probe cover's errs-set is nonempty, and the FIRST err sits at
enumeration index 0 (the all-false point errs: TRUE over FALSE). -/
theorem probeFirstErrIdx : firstErrIdx 8 probeCover = 0 := by
  have h0 : 0 ∈ errsIdx 8 probeCover := by
    refine mem_errsIdx_of_err 8 probeCover 0 (by decide) ?_
    rw [bitsOf8_0, evalRich_probeCover, sat_zero8]
    exact fun h => Bool.noConfusion h
  have hle : ((List.range (2 ^ 8)).filter (errB 8 probeCover)).headD 0 ≤ 0 :=
    filter_headD_le_range (2 ^ 8) (errB 8 probeCover) 0 h0
  show ((List.range (2 ^ 8)).filter (errB 8 probeCover)).headD 0 = 0
  omega

/-- The probe's computed first err IS the all-false point. -/
theorem probeFirstErr : firstErr 8 probeCover = List.replicate 8 false := by
  unfold firstErr
  rw [probeFirstErrIdx]
  exact bitsOf8_0

/-- **THE PROBE COVER ERRS AT THE COMPUTED FIRST ERR (PROVEN)** — by
over-prediction: the constant-TRUE prediction over the FALSE label. -/
theorem probeCover_errs :
    evalRich probeCover (firstErr 8 probeCover) ≠
      satOfBits (firstErr 8 probeCover) := by
  rw [probeFirstErr, evalRich_probeCover, sat_zero8]
  exact fun h => Bool.noConfusion h

/-- The probe cover is correct on the probe certificate. -/
theorem probeCover_correct : ∀ x ∈ probeCert, evalRich probeCover x = satOfBits x := by
  intro x hx
  simp only [probeCert, List.mem_singleton] at hx
  subst hx
  rw [evalRich_probeCover, probeA_on]

/-- **THE PROBE PAIR IS AN HONEST (F)-PAIR (PROVEN):** the singleton-wire
gate over wire 1 keyed to TRUE fires on the ON point `a`, so the pair
`(diffGate1 1, probeRest0)` DEFEATS the probe certificate. -/
theorem probeCover_pair_defeats : defPairF3 probeCert 0 (diffGate1 1) probeRest0 := by
  refine ⟨rfl, ?_⟩
  intro x hx
  simp only [probeCert, List.mem_singleton] at hx
  subst hx
  rw [evalRich_pairCirc, midEvalR_diffGate1 1 probeA, probeA_bit1,
    evalRich_probeRest0, probeA_on]
  rfl

/-- **SOURCE (b) VERDICT AT THE PROBE (PROVEN):** the cover errs at the
computed first err, the cover is correct on cert, the errs point is fresh —
and `MisclassAt` STILL FAILS: the probe (F)-pair is CORRECT at the first
err (both halves refuse over the FALSE label — `pairCorrect_at`'s case).
The cover's errs does not supply the per-pair misclassification. -/
theorem probe_misclass_false : ¬ B5J.MisclassAt probeCert 0 8 probeCover := by
  intro hM
  have hpair := hM (diffGate1 1) probeRest0 rfl probeCover_pair_defeats
  rw [probeFirstErr, evalRich_pairCirc,
    midEvalR_diffGate1 1 (List.replicate 8 false), rep8_bit1,
    evalRich_probeRest0, sat_zero8] at hpair
  exact hpair rfl

/-- The differing-bit reader (FILTERS, computable): the positions where two
points disagree, below `n`. -/
def diffBits (p a : List Bool) (n : Nat) : List Nat :=
  (List.range n).filter (fun i => p.getD i false != a.getD i false)

/-- **SOURCE (a) VERDICT AT THE PROBE (PROVEN):** the computed first err is
Hamming-1 from the cert's ON point — the differing bits are EXACTLY
position 1 — and `MisclassAt` still fails. The trajectory's Hamming-1
signature does not supply the misclassification: the naive hope is
falsified ON its own hypothesis, not argued away. -/
theorem probe_hamming1 :
    diffBits (firstErr 8 probeCover) probeA 8 = [1] := by
  rw [probeFirstErr]
  decide

theorem probe_hamming1_not_supply :
    diffBits (firstErr 8 probeCover) probeA 8 = [1] ∧
    ¬ B5J.MisclassAt probeCert 0 8 probeCover :=
  ⟨probe_hamming1, probe_misclass_false⟩

/-- The honest helper for the length-8 probes: a length-8 point distinct
from the ON point differs from it at some bit below 8. -/
theorem fresh8_diff (p : List Bool) (hplen : p.length = 8) (hpa : p ≠ probeA) :
    ∃ i : Nat, i < 8 ∧ p.getD i false ≠ probeA.getD i false :=
  fresh_not_full_agree p probeA 8 hplen probeA_len hpa

/-- **SOURCE (d) VERDICT AT THE PROBE (PROVEN):** NO errs point of the
probe cover misclassifies every (F)-pair — the errs-set ∩
pair-misclassification-points is EMPTY at the probe instance. Proof: an
errs point has a FALSE label (the cover is constant TRUE) and, being of
length 8 and not the ON point, differs from it at some bit `i`; the
singleton-wire gate over wire `i` keyed to the ON point's bit there is an
(F)-pair that REFUSES at the errs point — so that pair is CORRECT there. -/
theorem probe_errsChoice_false : ¬ ErrsChoice probeCert 0 8 probeCover := by
  rintro ⟨p, hpIn, hfresh, hpt⟩
  have hplen : p.length = 8 := errsFilter_mem_len hpIn
  have hperr : evalRich probeCover p ≠ satOfBits p := errsFilter_mem_err hpIn
  rw [evalRich_probeCover] at hperr
  have hoff : satOfBits p = false := by
    cases hs : satOfBits p with
    | false => rfl
    | true => rw [hs] at hperr; exact absurd rfl hperr
  have hpa : p ≠ probeA := by
    intro he
    rw [he, probeA_on] at hoff
    exact Bool.noConfusion hoff
  obtain ⟨i, hi, hne⟩ := fresh8_diff p hplen hpa
  cases hb_a : probeA.getD i false with
  | false =>
    have hne' : p.getD i false ≠ false := by rw [hb_a] at hne; exact hne
    have hb_p : p.getD i false = true := by
      cases hb2 : p.getD i false with
      | false => exact absurd hb2 hne'
      | true => rfl
    have hpair : defPairF3 probeCert 0 (diffGate0 i) probeRest0 := by
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [probeCert, List.mem_singleton] at hx
      subst hx
      rw [evalRich_pairCirc, midEvalR_diffGate0 i probeA, hb_a,
        evalRich_probeRest0, probeA_on]
      rfl
    have hvals : evalRich (pairCirc (diffGate0 i) probeRest0) p = satOfBits p := by
      rw [evalRich_pairCirc, midEvalR_diffGate0 i p, hb_p,
        evalRich_probeRest0, hoff]
      rfl
    exact hpt (diffGate0 i) probeRest0 rfl hpair hvals
  | true =>
    have hne' : p.getD i false ≠ true := by rw [hb_a] at hne; exact hne
    have hb_p : p.getD i false = false := by
      cases hb2 : p.getD i false with
      | false => rfl
      | true => exact absurd hb2 hne'
    have hpair : defPairF3 probeCert 0 (diffGate1 i) probeRest0 := by
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [probeCert, List.mem_singleton] at hx
      subst hx
      rw [evalRich_pairCirc, midEvalR_diffGate1 i probeA, hb_a,
        evalRich_probeRest0, probeA_on]
      rfl
    have hvals : evalRich (pairCirc (diffGate1 i) probeRest0) p = satOfBits p := by
      rw [evalRich_pairCirc, midEvalR_diffGate1 i p, hb_p,
        evalRich_probeRest0, hoff]
      rfl
    exact hpt (diffGate1 i) probeRest0 rfl hpair hvals

/-- **THE STRONGER PROBE VERDICT (PROVEN):** NO fresh LENGTH-8 point at all
misclassifies every (F)-pair at the probe instance — for a FALSE-labeled
fresh point the differing-bit (F)-pair is correct there; for a TRUE-labeled
fresh point the CONSTANT-TRUE (F)-pair is correct there (it fires at the
ON cert point, so it is an honest (F)-pair, and it fires at `p` too).
THE LENGTH-8 SCOPE, HONEST: the selection obligation's points carry
`p.length = n`, and the errs filter only carries length-`n` points; a
SHORTER fresh point that getD-agrees with the ON cert point on all 8 bits
(e.g. `[false, true]`) can satisfy `MisclassAtPoint` — it is outside the
errs filter and outside the selection obligation's shape, so the probe's
step is genuinely blocked IN THE OBLIGATION'S OWN SHAPE, and this is named,
not papered over. -/
theorem probe_misclassAtPoint_nowhere :
    ∀ p : List Bool, p.length = 8 → p ∉ probeCert →
      ¬ MisclassAtPoint probeCert 0 p := by
  intro p hplen hfresh hpt
  have hpa : p ≠ probeA := by
    intro he
    rw [he] at hfresh
    exact hfresh probeA_mem
  obtain ⟨i, hi, hne⟩ := fresh8_diff p hplen hpa
  cases hb_a : probeA.getD i false with
  | false =>
    have hne' : p.getD i false ≠ false := by rw [hb_a] at hne; exact hne
    have hb_p : p.getD i false = true := by
      cases hb2 : p.getD i false with
      | false => exact absurd hb2 hne'
      | true => rfl
    have hpair : defPairF3 probeCert 0 (diffGate0 i) probeRest0 := by
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [probeCert, List.mem_singleton] at hx
      subst hx
      rw [evalRich_pairCirc, midEvalR_diffGate0 i probeA, hb_a,
        evalRich_probeRest0, probeA_on]
      rfl
    cases hs : satOfBits p with
    | false =>
      exact hpt (diffGate0 i) probeRest0 rfl hpair
        (by rw [evalRich_pairCirc, midEvalR_diffGate0 i p, hb_p,
          evalRich_probeRest0, hs]; rfl)
    | true =>
      have hpairT : defPairF3 probeCert 0 probeGateT probeRest0 := by
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [probeCert, List.mem_singleton] at hx
        subst hx
        rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, probeA_on]
        rfl
      exact hpt probeGateT probeRest0 rfl hpairT
        (by rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, hs]; rfl)
  | true =>
    have hne' : p.getD i false ≠ true := by rw [hb_a] at hne; exact hne
    have hb_p : p.getD i false = false := by
      cases hb2 : p.getD i false with
      | false => rfl
      | true => exact absurd hb2 hne'
    have hpair : defPairF3 probeCert 0 (diffGate1 i) probeRest0 := by
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [probeCert, List.mem_singleton] at hx
      subst hx
      rw [evalRich_pairCirc, midEvalR_diffGate1 i probeA, hb_a,
        evalRich_probeRest0, probeA_on]
      rfl
    cases hs : satOfBits p with
    | false =>
      exact hpt (diffGate1 i) probeRest0 rfl hpair
        (by rw [evalRich_pairCirc, midEvalR_diffGate1 i p, hb_p,
          evalRich_probeRest0, hs]; rfl)
    | true =>
      have hpairT : defPairF3 probeCert 0 probeGateT probeRest0 := by
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [probeCert, List.mem_singleton] at hx
        subst hx
        rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, probeA_on]
        rfl
      exact hpt probeGateT probeRest0 rfl hpairT
        (by rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, hs]; rfl)

/-- **THE PROBE CERTIFICATE CARRIES THE S2 INVARIANT (PROVEN):** uniformity
(trivial), mutual separation (vacuous on a singleton), and the resistance
clause at rung 0: every 0-gate circuit is the empty OR (constant FALSE),
which errs on the ON point. So the probe is a legitimate instance ON the
invariant's own domain. -/
theorem probeCert_inv : B5F.CertInvAC0 0 1 8 probeCert := by
  refine ⟨probeCert_uniform, ?_, ?_⟩
  · intro x hx y hy hne
    simp only [probeCert, List.mem_singleton] at hx hy
    rw [hx, hy] at hne
    exact absurd rfl hne
  · intro c hsize _hsupp _hwidth
    cases c with
    | mk gs =>
      have hgs : gs = [] := by
        cases gs with
        | nil => rfl
        | cons x xs =>
          simp only [richSize_mk, List.length_cons] at hsize
          omega
      subst hgs
      refine ⟨probeA, by simp [probeCert], ?_⟩
      have h0 : evalRich (Ac0Rich.mk []) probeA = false := rfl
      rw [h0, probeA_on]
      exact fun h => Bool.noConfusion h

/-- **THE S2 SELECTION OBLIGATION'S INSTANCE IS FALSE AT THE PROBE
(PROVEN):** at `(s, w, n, cert) = (0, 1, 8, probeCert)` — a certificate
genuinely carrying `CertInvAC0` (`probeCert_inv`) — no fresh length-8 point
misclassifies every (F)-pair (`probe_misclassAtPoint_nowhere`), and the ON
point itself fails too (every (F)-pair is CORRECT on cert by its own
defeats clause). A banked negative at the toy scale: the selection load is
genuinely data, never automatic. -/
theorem probe_selAC0_instance_false :
    ¬ ∃ p : List Bool, p ∉ probeCert ∧ p.length = 8 ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = 0 →
        defPairF3 probeCert 0 g rest →
        evalRich (pairCirc g rest) p ≠ satOfBits p := by
  rintro ⟨p, hfresh, hplen, hpt⟩
  by_cases hpa : p = probeA
  · subst hpa
    have hpairT : defPairF3 probeCert 0 probeGateT probeRest0 := by
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [probeCert, List.mem_singleton] at hx
      subst hx
      rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, probeA_on]
      rfl
    have hvals : evalRich (pairCirc probeGateT probeRest0) probeA
        = satOfBits probeA := by
      rw [evalRich_pairCirc, midEvalR_probeGateT, evalRich_probeRest0, probeA_on]
      rfl
    exact hpt probeGateT probeRest0 rfl hpairT hvals
  · exact probe_misclassAtPoint_nowhere p hplen hfresh
      (fun g rest hs hpf => hpt g rest hs hpf)

/-- **THE PACKAGED VERDICT (source (b), PROVEN):** all of the constructive
route's deliverables hold at the probe (correctness, the errs at the
computed first err, derived freshness), and the misclassification half is
FALSE there. -/
theorem probe_coverErrs_not_supply :
    (∀ x ∈ probeCert, evalRich probeCover x = satOfBits x) ∧
    (evalRich probeCover (firstErr 8 probeCover) ≠
      satOfBits (firstErr 8 probeCover)) ∧
    (firstErr 8 probeCover ∉ probeCert) ∧
    ¬ B5J.MisclassAt probeCert 0 8 probeCover := by
  refine ⟨probeCover_correct, probeCover_errs, ?_, probe_misclass_false⟩
  exact pairErrsIntersection_fresh probeCover_correct probeCover_errs

/-! ### 5. THE HONESTY LEDGER (what closed, what the probe says, the
instrument's plan) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the pair-err case split `pairErrsAt_iff` (the pair's OWN values decide the
  err at a point — the cover's value appears nowhere) with the clean-case
  lemmas `overPred_errs` / `over_pred_pair_errs` (the cover's over-
  prediction carried as an INERT hypothesis) / `pairMiss_errs` /
  `pairCorrect_at` / `pairOver_of_gate` / `pairOver_of_rest`;
- the clean-case assemblies `misclassAtPoint_overpred_case` /
  `misclassAtPoint_miss_case` (sufficient data forms about the pairs,
  never the cover);
- the ∃-datum `ErrsChoice` (the loop's freedom made precise) with the
  membership lemmas (`mem_errsFilter_of_errIdx`, `firstErr_mem_errsFilter`,
  `errsFilter_mem_len`, `errsFilter_mem_err`, `errsFilter_mem_of_err`), the
  pin `misclassAt_iff_point` (`Iff.rfl`), the bridge that runs
  `errsChoice_of_misclassAt` (`MisclassAt` ⟹ `ErrsChoice` — `ErrsChoice`
  is the WEAKER datum), the intersection-question pin
  `errsChoice_iff_pairErrsIntersection`, and the closed selection rule
  `step_of_errsChoice` / `trackInvAC0_step_errsChoice`;
- THE PROBE (§4): `probeCert_inv` (the invariant holds), `probeCover_errs`,
  `probeCover_correct`, `probeCover_pair_defeats`, `probe_misclass_false`
  (sources (a)+(b) die at the probe), `probe_hamming1` /
  `probe_hamming1_not_supply` ((a) falsified ON its own hypothesis),
  `probe_errsChoice_false` ((d) answered NO at the probe),
  `probe_misclassAtPoint_nowhere` (length-8 scope, named) /
  `probe_selAC0_instance_false` (the selection obligation's instance FALSE
  at an invariant-carrying certificate — the step blocked outright at the
  probe), `probe_coverErrs_not_supply` (the packaged verdict).

**THE ANALYSIS'S CONCLUSION (which source can supply `MisclassAt`):**
NONE of the four candidate sources supplies it at the computed errs point.
(a) the trajectory's Hamming-1 signature — no circuit-level constraint;
falsified at the probe, where the entering point IS Hamming-1 from the ON
cert point and `MisclassAt` fails. (b) the cover's structure — the pair's
err at a point is decided by the PAIR'S OWN values (`pairErrsAt_iff`); the
cover's errs constrains no cert-defeating circuit off cert; falsified at
the probe (the probe pair is an honest (F)-pair, correct at the first
err). (c) the per-pair data form — closed as a source by B5J's named
non-reversal (the batch escape varies the point per pair; the one-point
datum does not assemble). (d) the direct construction — the loop's freedom
is real (`ErrsChoice` is strictly weaker than `MisclassAt`, and the bridge
`errsChoice_of_misclassAt` banks the direction that runs), but the ∃-datum
is a GENUINE data question: answered NO at the probe, where even the
stronger length-8 all-fresh-points form fails and the selection
obligation's instance is FALSE on the invariant's own domain.

**THE INSTRUMENT'S PLAN (the s2 rows' intersection check; `record/data/
q1b_intersection.py`, run against `s2_sweep_results.json`):** for each
rung/step of the rows (n = 6 s = 1..3; n = 8 s = 1, 2, 3): rebuild the
support-≤2 gate class (function-deduped), the level-≤(s+1) OR-function
class (the (F)-pair circuits are EXACTLY these, by `rich_decomp` — the
pair's err depends only on the pair circuit's OR-function), and the valid
pairs (the OR-functions CORRECT ON CERT — exactly `defPairF3`'s second
clause); take the loop's cover at the ENTERING step = that step's OWN
min/greedy cover (`cover_events[k-1]` — NOT the union of the steps' covers:
each step's cover is admissible on the CURRENT cert, the union is not;
cross-checked: the step cover's first err equals the rows' appended point
A[k] at every step); compute its errs-set over the 2^n enumeration; then
decide, per errs point, whether EVERY valid pair errs there
(`ErrsChoice`) and whether every valid pair errs at the first err
(`MisclassAt`), plus the stronger all-fresh-points form (the probe's
analogue). HONEST CAVEATS, carried: the instrument enumerates support-≤2
gates only — a NO verdict is GENUINE (the falsifying pair is a real Lean
(F)-pair, as at the probe); a YES verdict is window-relative (a wider gate
class could kill it); the class IS complete at the window, so the window
verdicts are exact AT the window's class. NO P vs NP claim anywhere; a NO
at a rung is a banked negative, exactly as at the probe.
-/

end B5K
