import LeanReceipts.Block5
import LeanReceipts.Block5c
import Mathlib.Tactic

/-!
# B5D — THE CONDITIONAL CLOSURE: the corrected invariant's ∀s form,
with the selection isolated as a HYPOTHESIS

SCOPE: toy-invariant work only — the toy encoding's certificate algebra
(satOfBits / dnfVal / termSat / Lit / covers over fixed-width Bool lists).
NOT a complexity claim. There is NO P = NP and NO P != NP claim of any
kind here or downstream.

WHAT THIS FILE BANKS (pre-bank step 3 — so that when the selection
argument (step 2) lands, the general case is a one-line application):

1. **THE 0-CASE, BANKED SEPARATELY:** `trackInvC_zero : TrackInvC 0` —
   the corrected invariant at rung zero, via the singleton ON
   certificate `['0100']` at n = 4 (the empty 0-term DNF evaluates
   `false` everywhere, and the point is SAT). The banked base in
   Block5.lean is `Closure.trackInvC_one : TrackInvC 1`; the 0-case was
   not banked, so it is proven here from the definitions, honestly.
2. **THE SELECTION HYPOTHESIS, EXACTLY PACKAGED:** `SelC` — the
   ∀-closure of `B5C.trackInvC_step_exists`'s conclusion: for every
   rung s and every certificate carrying `CertInvC s n cert`, exhibit
   an entering point p with (i) `p ∉ cert`, (ii) `p.length = n`, and
   (iii) p misclassifies EVERY (F)-pair (`defPairF cert s t rest`).
   This is the hypothesis the selection argument (step 2) must
   instantiate; `selC_iff_step_exists_all` pins that its content is
   EXACTLY the ∀-closure of the named sorry's statement — no more,
   no less.
3. **THE CONDITIONAL CLOSURE (PROVEN):** `trackInvC_all_conditional` —
   `SelC → ∀ s, TrackInvC s`, by induction on s: the base from the
   banked `trackInvC_zero` (this file) and, for the step, the
   certificate from the induction hypothesis feeds `SelC` at s to
   produce the entering point p, and `B5C.trackInvC_step` concludes
   `TrackInvC (s + 1)` — one line per step, as designed.
4. **THE FROM-ONE VARIANT:** `trackInvC_all_from_one_conditional` —
   the same closure with the induction started at the BANKED base
   `Closure.trackInvC_one : TrackInvC 1` and the s ≥ 1 half carried by
   the hypothesis; the 0-case is not needed here. Both shapes are
   banked so either base convention plugs in.
5. **THE BATCH VARIANT:** `SelCBatch` and
   `trackInvC_all_batch_conditional` — the parallel conditional for
   the batch form, wired through `B5C.trackInvC_step_batch`. The
   honest wrinkle (paper-form §2): the A-set grows by MORE than one
   point per rung, and the batch selection is NOT reducible to the
   one-point selection — the batch (F)-condition only says SOME batch
   point errs on each (F)-pair, and the erring point may vary with
   the pair, so no single p witnesses them all. That is why the batch
   conditional is banked separately, with its own induction. The
   converse reduction DOES hold and is banked: `selCBatch_of_selC` —
   a singleton batch satisfies `BatchNew` (internal separation
   vacuous, cross-separation from `p ∉ cert` via
   `Step.offSeparated_of_ne`), so the one-point selection implies the
   batch selection.

HONESTY: `SelC` / `SelCBatch` are HYPOTHESES, never discharged by
trickery — every theorem here that closes carries them as hypotheses,
and the file has ZERO sorries. The conditionality lives in the
hypotheses, which is exactly their value: step 2's selection argument
instantiates them.

**No P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000

namespace B5D

open Closure Step B5C

/-! ### The 0-case, banked separately -/

/-- **RUNG ZERO of the corrected track (PROVEN):** the singleton ON
certificate `['0100']` at n = 4 carries `TrackInvC 0`: the 0-term DNF
(the empty term list) evaluates `false` on every point, and the point
is SAT (`satOfBits = true`), so the resistance clause holds vacuously
strongly. Uniformity and mutual separation are trivial for a
singleton. This is the base the induction from 0 uses; the BANKED
base `Closure.trackInvC_one : TrackInvC 1` starts the from-one
variant below. -/
theorem trackInvC_zero : TrackInvC 0 := by
  refine ⟨4, [false :: true :: false :: false :: []], ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    subst ha
    simp
  · intro x hx y hy hne
    simp at hx hy
    subst hx
    subst hy
    exact absurd rfl hne
  · intro terms hterms
    have hnil : terms = [] := by
      cases terms with
      | nil => rfl
      | cons t ts => simp only [List.length_cons] at hterms; omega
    subst hnil
    refine ⟨false :: true :: false :: false :: [], by simp, ?_⟩
    simp [dnfVal, satOfBits, parseLen, parseLenF, satF, evalF]

/-! ### The selection hypothesis, exactly packaged -/

/-- **THE SELECTION HYPOTHESIS (the conditional closure's load):**
the ∀-closure of `B5C.trackInvC_step_exists`'s conclusion, verbatim.
For every rung `s` and every certificate `cert` carrying
`CertInvC s n cert`, exhibit the entering point p with
  (i)   `p ∉ cert` (feeds C1, which is free), and
  (ii)  `p.length = n` (the uniformity datum), and
  (iii) p misclassifies EVERY (F)-pair: for every `(t, rest)` with
        `rest.length = s` and `defPairF cert s t rest`, the point p
        errs on `t :: rest`.
This is EXACTLY what the selection argument (step 2) must provide;
`selC_iff_step_exists_all` below pins the packaging. -/
def SelC : Prop :=
  ∀ (s : Nat) (n : Nat) (cert : List (List Bool)), CertInvC s n cert →
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p

/-- The packaging pin: `SelC` is EXACTLY the ∀-closure of the named
sorry `B5C.trackInvC_step_exists`'s statement — same conclusion, same
hypotheses, quantified over all `(cert, s, n)` instances. When step
2's selection argument proves that statement in general, `SelC`
follows by this iff; conversely `SelC` at one instance gives the
sorry's statement back (`trackInvC_step_exists_of_sel`). -/
theorem selC_iff_step_exists_all :
    SelC ↔ ∀ (cert : List (List Bool)) (s : Nat) (n : Nat),
      CertInvC s n cert →
      ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
        ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
          defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  constructor
  · intro hsel cert s n hcert
    exact hsel s n cert hcert
  · intro hall s n cert hcert
    exact hall cert s n hcert

/-- The one-instance elimination: `SelC` at the instance `(cert, s, n)`
IS the named sorry `B5C.trackInvC_step_exists`'s statement for that
instance — the one-line application step 2's result plugs into. -/
theorem trackInvC_step_exists_of_sel (hsel : SelC)
    (cert : List (List Bool)) (s : Nat) (n : Nat) (hcert : CertInvC s n cert) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p :=
  hsel s n cert hcert

/-! ### THE CONDITIONAL CLOSURE -/

/-- **THE CONDITIONAL CLOSURE (PROVEN, zero sorries):** given the
selection hypothesis `SelC`, the corrected invariant holds at EVERY
rung. By induction on s:
- base 0: `trackInvC_zero` (banked above);
- step s → s+1: the induction hypothesis hands a certificate `cert`
  with `CertInvC s n cert`; `SelC` at that instance produces the
  entering point p; `B5C.trackInvC_step` — fully proven in Block5c,
  conditional on exactly this exhibition — concludes
  `TrackInvC (s + 1)`. One line per step.
The theorem's value is exactly that step 2's selection argument
instantiates `hsel`; nothing here discharges it. -/
theorem trackInvC_all_conditional (hsel : SelC) : ∀ s : Nat, TrackInvC s := by
  intro s
  induction s with
  | zero => exact trackInvC_zero
  | succ s ih =>
    obtain ⟨n, cert, hcert⟩ := trackInvC_iff_body.mp ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s n cert hcert
    exact trackInvC_step cert s n p hcert hp hplen hF

/-- **THE FROM-ONE VARIANT (PROVEN):** the same closure with the
induction started at the BANKED base `Closure.trackInvC_one :
TrackInvC 1` — the 0-case is not needed. The step runs from s ≥ 1
exactly as above; `Nat.rec`'s successor case never re-enters the
base, so the wiring is identical. -/
theorem trackInvC_all_from_one_conditional (hsel : SelC) :
    ∀ s : Nat, 1 ≤ s → TrackInvC s := by
  have step : ∀ s : Nat, TrackInvC s → TrackInvC (s + 1) := by
    intro s ih
    obtain ⟨n, cert, hcert⟩ := trackInvC_iff_body.mp ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s n cert hcert
    exact trackInvC_step cert s n p hcert hp hplen hF
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact trackInvC_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-! ### The batch variant -/

/-- **THE BATCH SELECTION HYPOTHESIS:** the batch-conditional's load —
the ∀-closure of the batch step's remaining obligation. For every
rung `s` and every certificate carrying `CertInvC s n cert`, exhibit a
batch with `BatchNew cert n batch` (fresh, length-n, internally and
cross OFF-separated) whose points jointly cover the (F)-pairs: every
(F)-pair is misclassified by SOME batch point.

THE HONEST WRINKLE (paper-form §2, banked as a fact of the
packaging): the batch selection is NOT reducible to the one-point
selection `SelC` — the batch (F)-condition only guarantees some batch
point errs on each (F)-pair, and the erring point may VARY with the
pair, so no single p witnesses them all. The reduction runs the other
way (`selCBatch_of_selC` below). -/
def SelCBatch : Prop :=
  ∀ (s : Nat) (n : Nat) (cert : List (List Bool)), CertInvC s n cert →
    ∃ batch : List (List Bool), BatchNew cert n batch ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → ∃ p ∈ batch, dnfVal (t :: rest) p ≠ satOfBits p

/-- **THE BATCH CONDITIONAL CLOSURE (PROVEN, zero sorries):** given
the batch selection hypothesis `SelCBatch`, the corrected invariant
holds at every rung — the honest multi-point shape, wired through
`B5C.trackInvC_step_batch`. Same induction: base from
`trackInvC_zero`, step from the certificate plus the batch plus
`trackInvC_step_batch`. -/
theorem trackInvC_all_batch_conditional (hsel : SelCBatch) :
    ∀ s : Nat, TrackInvC s := by
  intro s
  induction s with
  | zero => exact trackInvC_zero
  | succ s ih =>
    obtain ⟨n, cert, hcert⟩ := trackInvC_iff_body.mp ih
    obtain ⟨batch, hbat, hF⟩ := hsel s n cert hcert
    exact trackInvC_step_batch cert s n batch hcert hbat hF

/-- **THE BATCH VARIANT FROM ONE (PROVEN):** the batch closure with
the induction started at the banked base `Closure.trackInvC_one`. -/
theorem trackInvC_all_batch_from_one_conditional (hsel : SelCBatch) :
    ∀ s : Nat, 1 ≤ s → TrackInvC s := by
  have step : ∀ s : Nat, TrackInvC s → TrackInvC (s + 1) := by
    intro s ih
    obtain ⟨n, cert, hcert⟩ := trackInvC_iff_body.mp ih
    obtain ⟨batch, hbat, hF⟩ := hsel s n cert hcert
    exact trackInvC_step_batch cert s n batch hcert hbat hF
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact trackInvC_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-- **THE CONVERSE REDUCTION (PROVEN):** the one-point selection
implies the batch selection — a singleton batch satisfies `BatchNew`
(the length/freshness clause from (i)+(ii); the internal-separation
clause vacuous; the cross-separation clause from `p ∉ cert` via
`Step.offSeparated_of_ne`), and its single point covers every
(F)-pair by (iii). So the one-point conditional subsumes the batch
one as a HYPOTHESIS-strength statement: `SelC → SelCBatch`. (The
reverse fails — see `SelCBatch`'s doc.) -/
theorem selCBatch_of_selC (hsel : SelC) : SelCBatch := by
  intro s n cert hcert
  obtain ⟨p, hp, hplen, hF⟩ := hsel s n cert hcert
  refine ⟨[p], ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [List.mem_singleton] at hq
      rw [hq]
      exact ⟨hplen, hp⟩
    · intro q1 hq1 q2 hq2 hne
      simp at hq1 hq2
      subst hq1
      subst hq2
      exact absurd rfl hne
    · intro q hq b hb
      rw [List.mem_singleton] at hq
      subst hq
      exact Step.offSeparated_of_ne (fun he => hp (by rw [he]; exact hb))
  · intro t rest hlen hpair
    exact ⟨p, List.mem_singleton.mpr rfl, hF t rest hlen hpair⟩

end B5D
