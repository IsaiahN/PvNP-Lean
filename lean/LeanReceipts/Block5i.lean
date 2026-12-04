import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5d
import LeanReceipts.Block5f
import Mathlib.Tactic

/-!
# B5I — THE S2 SIDE'S QUEUED REFORMULATION: the SelAC0 discharge's honest
trajectory, mirroring the S0 side (Block5e's depth-conditional forms +
the batch-escape)

THE CONTEXT (the two falsifications this file works around):

1. **THE S2 FALSIFICATION** (S2PLACE's bank, record/data/s2_placement.json —
   the placement analysis re-run on the banked s2_sweep rows, 6 rungs,
   record_crosscheck_all_match = true): the S2 placement condition
   `B5F.HeadLockedAtS2` is **FALSIFIED AT ALL 6 RUNGS** — NO certified head
   `h ≤ 2k_deep` leaves every recorded cover gate head-locked, because
   `h_min = P + 1 > 2k_deep` everywhere (the admissible-head reading: a head
   h locks a gate of max wire P iff `P < h`, so h_min = P + 1, and
   admissibility needs `h ≤ 2k_deep`). The falsifiers come in exactly TWO
   structures:
   - the **BOUNDARY-GATE structure** (max_wire == 2k_deep): at n = 6
     (s = 1, 2, 3) and n = 8 s = 1, P = 2 = 2k_deep, boundary_gate_count
     1–4, escape_gate_count 0 — the falsification is "one head short"
     (h_min = 2k_deep + 1), and the rows' escape reading is YES only
     VACUOUSLY (no beyond-tip gate exists to exclude);
   - the **BEYOND-TIP / ESCAPE structure** (max_wire > 2k_deep): at n = 8
     s = 2, 3, P = 7 > 6 = 2k_deep — the step-9 cover gate over wires
     `[1, 7]` (truth table `0010`) reads ONE PAST the tip's depth 6,
     `matches_lean_escapeGate = true`, banked kernel-checked as
     `B5F.escapeGate` — and the escape reading is NO as well: a beyond-tip
     gate is excluded by NO `h ≤ 2k_deep` by the head's own form
     (`HeadLockedAtS2 h` needs `h ≥ max_wire + 1 > 2k_deep + 1`).
2. **THE S0 TRAJECTORY TO MIRROR** (read first, per the task): Block5e —
   the transfer engine re-parameterized to the ARBITRARY certified head h
   (`dnfVal_congr_head`; the old k-forms kept as corollaries), the
   HYPOTHESIS-forms consuming the certified head datum (`TailHeadLockedH`
   D1′ / `RepairHeadLockedH` D2′), the pinning-frontier one-number block
   (`pinDepthOf` / `pinFrontierOf` / the `witnessCovers` slot /
   `pinFrontier` / the candidate law `D1OneNumberLaw`), and the
   batch-escape observation `batchF_of_pairwiseData`: the batch
   (F)-condition's point-existential sits INSIDE the per-pair quantifier,
   so the consumed datum is PER-PAIR — for each (F)-pair, SOME OFF batch
   point + SOME head witness locking THAT PAIR'S terms; NO SINGLE HEAD
   must exclude the rung-wide frontier. Block5d supplies the batch
   conditional closure (`SelCBatch`, `trackInvC_all_batch_conditional`)
   and the singleton reduction (`selCBatch_of_selC`). Block5f banks the
   S2 side's k-pinned placement forms (`TailHeadLockedS2` /
   `RestHeadLockedS2` / `PairHeadLockedS2`, all pinned at `2 * k`) and the
   one-point packaging (`SelAC0`, `certInvAC0_extend`).

WHAT THIS FILE BANKS (the S0 trajectory mirrored at S2, zero sorries):

1. **THE S2 BATCH (F)-CONDITION:** `BatchNewS2 cert n batch` (Block5d's
   `BatchNew` at S2, verbatim: the length/freshness clause, the internal
   OFF-separation, the cross-separation) + `defPairF3Batch cert s batch`
   — the S2 batch form: for every (F)-pair `(g, rest)`, SOME batch point
   errs on `g :::: rest`. The point-existential sits INSIDE the per-pair
   quantifier — the S2 analogue of `batchF_of_pairwiseData`'s structure.
2. **THE S2 PAIRWISE-TO-BATCH BRIDGE:** `SelAC0Batch` (the batch selection
   hypothesis, the ∀-closure, mirroring `B5D.SelCBatch`) and
   `selAC0Batch_of_selAC0 : SelAC0 → SelAC0Batch` — the singleton batch
   (mirroring `B5D.selCBatch_of_selC`: `BatchNewS2` of a singleton via
   `Step.offSeparated_of_ne`; internal separation vacuous).
3. **THE S2 PLACEMENT-REFORMULATED HELPERS:** `HeadLockedAtS2`
   generalized to the certified head h as the parameter — the
   HYPOTHESIS-forms `TailHeadLockedS2H` / `RestHeadLockedS2H` /
   `PairHeadLockedS2H` consuming the datum (each pinned definitionally to
   its B5F 2k-form — generalization, NOT weakening); the S2 pinFrontier
   analogue `pinDepthOfGate` (= `B5F.gateMaxWire`, the deepest wire a
   gate reads) / `gatePinFrontierOf` (the max over the recorded covers) /
   the `witnessGateCoversS2` slot; the S2PLACE classification
   (`gateLockedAt2k` / `gateBoundaryAt2k` / `gateEscapeAt2k`, with the
   proven trichotomy and the proven `HeadLockedAtS2 (2 * k) ↔
   gateLockedAt2k` one-number bridge); and the S2 one-number form
   candidates from S2PLACE's data — the boundary-gate structure
   (candidate law A, the S0 mirror `2k > P`) and the beyond-tip structure
   (candidate law B, the escape reading) — BOTH stated as honest
   candidates, NO clean law invented.
4. **THE S2 CONDITIONAL CLOSURES:** `certInvAC0_extend_batch` (the batch
   step, mirroring `B5C.certInvC_extend_batch`), `trackInvAC0_step_batch`,
   `trackInvAC0Batch_conditional` and the from-one variant (mirroring
   `B5D.trackInvC_all_batch_conditional`, from the banked bases
   `B5F.trackInvAC0_zero` / `B5F.trackInvAC0_one`), plus the data-matched
   batch wrappers `selAC0Batch_dataMatched` / `selAC0Batch_dataMatched_k`.
5. **THE BATCH-ESCAPE'S S2 ANALOGUE:** `PairwiseDataS2` (the per-pair data
   form: for each (F)-pair, some OFF batch point + some ON tip + SOME head
   witness locking THAT pair's gates at THAT pair's own head h) and the
   proven bridge `batchF3_of_pairwiseData` (mirroring
   `B5E.batchF_of_pairwiseData`), plus the k-form contrast
   `batchF3_of_pairwiseData_k` (the single-head `2k` serving ALL pairs —
   the stronger precondition the rows falsify).

THE HONESTY (carried throughout): every placement helper is a HYPOTHESIS
(the datum empirical — the S2PLACE verdicts are in its docs, never
discharged); the falsifications are carried in the docs verbatim; the
generalization to the arbitrary head h is pinned definitionally to the
banked 2k-forms (Iff.rfl pins), so NO statement is weakened; the
per-pair head datum's realizability at the failing rungs is OPEN (the
rows read the single-head question and answer NO at every rung); and the
`BatchNewS2` construction obligation for the collected points remains a
SEPARATE obligation (the B5D wrinkle: the per-pair witnesses' points need
not be mutually fresh/separable, and `selAC0Batch_of_selAC0` does not run
backwards). Every definition is a FILTER on the receipts and the rows,
never a claim about SAT or circuits. A rung that fails is a banked
negative. **There is NO P = NP claim and NO P != NP claim of any kind
here or downstream. NO P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000

namespace B5I

open B5F

/-! ### 1. THE S2 BATCH DATA + THE S2 BATCH (F)-CONDITION

Block5d's `B5C.BatchNew` at S2, verbatim (the batch's internal separation
+ the cross-separation + the length/freshness clause), and Block5d's batch
(F)-condition at S2: the point-existential INSIDE the per-pair quantifier.
-/

/-- **THE S2 BATCH CONDITION** (the S2 analogue of `B5C.BatchNew`,
verbatim modulo the name): every batch point is fresh and of length n;
the batch is internally OFF-separated; and it is OFF-separated from cert.
This is the data the batch step's separation clause consumes (the wiring
`mutuallySep_append_batch` is kernel-checked Block4/B5C, reused verbatim). -/
def BatchNewS2 (cert : List (List Bool)) (n : Nat) (batch : List (List Bool)) : Prop :=
  (∀ p ∈ batch, p.length = n ∧ p ∉ cert) ∧
  (∀ p ∈ batch, ∀ q ∈ batch, p ≠ q → offSeparated p q) ∧
  (∀ p ∈ batch, ∀ b ∈ cert, offSeparated p b)

/-- **THE S2 BATCH (F)-CONDITION** — the S2 batch form: for every (F)-pair
`(g, rest)` (exactly-s-gate rest, pair circuit `g :::: rest` defeating
cert), SOME batch point errs on `g :::: rest`.

THE STRUCTURAL POINT (the batch-escape's form, mirrored from
`B5E.batchF_of_pairwiseData`): the point-existential sits INSIDE the
per-pair quantifier — the erring batch point may VARY with the pair, so
the datum this condition consumes is PER-PAIR (point, head-witness) data;
NO SINGLE batch point and NO SINGLE certified head must serve the
rung-wide frontier. This is exactly the S0 batch form's shape
(`B5D.SelCBatch`'s second conjunct) at the rich measure. -/
def defPairF3Batch (cert : List (List Bool)) (s : Nat) (batch : List (List Bool)) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    ∃ p ∈ batch, evalRich (pairCirc g rest) p ≠ satOfBits p

/-! ### 2. THE S2 BATCH SELECTION HYPOTHESIS + THE SINGLETON REDUCTION
(mirroring `B5D.SelCBatch` / `B5D.selCBatch_of_selC`) -/

/-- **THE S2 BATCH SELECTION HYPOTHESIS** (the batch-conditional's load,
mirroring `B5D.SelCBatch` verbatim at the rich measure): for every rung
`s`, every support bound `w`, every width `n`, and every certificate
carrying the S2 invariant, exhibit a batch with `BatchNewS2 cert n batch`
whose points JOINTLY cover the (F)-pairs: every (F)-pair is misclassified
by SOME batch point (`defPairF3Batch`).

THE HONEST WRINKLE (banked as a fact of the packaging, mirroring B5D's):
the batch selection is NOT reducible to the one-point selection `SelAC0`
— the batch (F)-condition only guarantees some batch point errs on each
(F)-pair, and the erring point may VARY with the pair, so no single p
witnesses them all. The reduction runs the OTHER way
(`selAC0Batch_of_selAC0` below). -/
def SelAC0Batch : Prop :=
  ∀ (s w n : Nat) (cert : List (List Bool)), B5F.CertInvAC0 s w n cert →
    ∃ batch : List (List Bool), BatchNewS2 cert n batch ∧ defPairF3Batch cert s batch

/-- The packaging pin: `SelAC0Batch` is EXACTLY the ∀-closure of the batch
selection obligation over all `(cert, s, w, n)` instances — no more, no
less (`B5D.selC_iff_step_exists_all`'s S2 batch analogue). -/
theorem selAC0Batch_iff_closure :
    SelAC0Batch ↔ ∀ (cert : List (List Bool)) (s w n : Nat), B5F.CertInvAC0 s w n cert →
      ∃ batch : List (List Bool), BatchNewS2 cert n batch ∧ defPairF3Batch cert s batch := by
  constructor
  · intro hsel cert s w n hcert
    exact hsel s w n cert hcert
  · intro hall s w n cert hcert
    exact hall cert s w n hcert

/-- The one-instance elimination: `SelAC0Batch` at the instance
`(cert, s, w, n)` IS the batch selection obligation for that instance —
the one-line application the batch selection argument's result plugs
into. -/
theorem selAC0Batch_elim (hsel : SelAC0Batch) (s w n : Nat) (cert : List (List Bool))
    (hcert : B5F.CertInvAC0 s w n cert) :
    ∃ batch : List (List Bool), BatchNewS2 cert n batch ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
        ∃ p ∈ batch, evalRich (pairCirc g rest) p ≠ satOfBits p :=
  hsel s w n cert hcert

/-- **THE SINGLETON REDUCTION (PROVEN, `B5D.selCBatch_of_selC`'s S2
analogue):** the one-point selection implies the batch selection — a
singleton batch satisfies `BatchNewS2` (the length/freshness clause from
`SelAC0`'s (i)+(ii); the internal-separation clause vacuous; the
cross-separation clause from `p ∉ cert` via `Step.offSeparated_of_ne`),
and its single point covers every (F)-pair by (iii). So the one-point
conditional subsumes the batch one as a HYPOTHESIS-strength statement.
(THE CONVERSE FAILS — see `SelAC0Batch`'s doc; the erring point may vary
per pair, and `selAC0Batch_of_selAC0` does not run backwards. This is the
honest wrinkle that makes the batch-escape a real escape candidate.) -/
theorem selAC0Batch_of_selAC0 (hsel : SelAC0) : SelAC0Batch := by
  intro s w n cert hcert
  obtain ⟨p, hp, hplen, hF⟩ := hsel s w n cert hcert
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
  · intro g rest hsize hpair
    exact ⟨p, List.mem_singleton.mpr rfl, hF g rest hsize hpair⟩

/-! ### 3. THE S2 PLACEMENT-REFORMULATED HELPERS: the certified head h as
the PARAMETER (the depth-conditional forms, mirroring Block5e's
re-parameterization)

Block5f banks the S2 placement helpers pinned at the tower tip's depth
`2 * k` (`B5F.TailHeadLockedS2` / `B5F.RestHeadLockedS2` /
`B5F.PairHeadLockedS2`). The S2PLACE data (and the S0 precedent:
Block5e's post-D-checker layer) require the head depth to be a FREE
parameter — the CERTIFIED head h. The H-forms below are the
HYPOTHESIS-forms consuming the certified head datum (never theorems —
the datum is empirical, and the rows falsify it at the sampled windows).
Each is pinned definitionally to its B5F 2k-form: the generalization
adds expressiveness and weakens NOTHING. -/

/-- **STRUCTURAL HELPER D2′ AT S2, ARBITRARY-HEAD FORM (HYPOTHESIS-FORM,
NOT A THEOREM — the datum is empirical):** the repairing gate's head-lock
at the certified head h — `B5F.TailHeadLockedS2`'s generalization (its
h := 2 * k instance, pinned by `tailHeadLockedS2H_h` below).

THE S2PLACE VERDICT CARRIED (record/data/s2_placement.json): FALSIFIED at
all 6 rungs on the single-head reading — the repairing gates' max wires
reach P = 2 at n = 6 (s = 1, 2, 3) and n = 8 s = 1 (h_min = P + 1 = 3 >
2k_deep = 2, the BOUNDARY structure) and P = 7 at n = 8 s = 2, 3 (h_min
= 8 > 2k_deep = 6, the BEYOND-TIP / ESCAPE structure: the step-9 gate
over wires `[1, 7]`, `B5F.escapeGate`, kernel-checked). NO certified head
h ≤ 2k_deep leaves every recorded cover gate head-locked at ANY rung. -/
def TailHeadLockedS2H (cert : List (List Bool)) (s n h : Nat) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
    defPairF3 cert s g rest → HeadLockedAtS2 h n g

set_option linter.unusedVariables false in
/-- **STRUCTURAL HELPER D1′ AT S2, ARBITRARY-HEAD FORM (HYPOTHESIS-FORM,
NOT A THEOREM):** the tail gates' head-lock at the certified head h —
`B5F.RestHeadLockedS2`'s generalization (its h := 2 * k instance, pinned
by `restHeadLockedS2H_h` below). The tail lock quantifies over ALL
s-gate rests, unconditionally on the pairs; the rows' falsification is
the same as D2′'s (the cover circuits' gates read past 2k at every
sampled k at the falsified rungs — the covers ARE the tails the next
step's gate repairs). -/

def RestHeadLockedS2H (cert : List (List Bool)) (s n h : Nat) : Prop :=
  ∀ (rest : Ac0Rich), richSize rest = s →
    ∀ rg ∈ rest.gates, HeadLockedAtS2 h n rg

/-- **THE PAIR HEAD-LOCK, ARBITRARY-HEAD FORM (HYPOTHESIS-FORM):** every
gate of every (F)-pair — the repairing gate AND the tail's gates — is
head-locked at the certified head h. This is the form the
misclassification transfer consumes (`B5F.misclassR_of_pairLock` takes
exactly this lock at its h), and the form the S2 batch machinery
consumes per-pair. `B5F.PairHeadLockedS2`'s generalization (its
h := 2 * k instance, pinned by `pairHeadLockedS2H_h` below). -/
def PairHeadLockedS2H (cert : List (List Bool)) (s n h : Nat) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    ∀ gg ∈ (pairCirc g rest).gates, HeadLockedAtS2 h n gg

/-- The parameterization pin (D2′ at S2): the k-pinned B5F form IS the
h := 2 * k instance of the arbitrary-head form (definitional — the
generalization weakens nothing). -/
theorem tailHeadLockedS2H_h (cert : List (List Bool)) (s n k : Nat) :
    TailHeadLockedS2H cert s n (2 * k) ↔ B5F.TailHeadLockedS2 cert s n k := Iff.rfl

/-- The parameterization pin (D1′ at S2): same definitional pin. -/
theorem restHeadLockedS2H_h (cert : List (List Bool)) (s n k : Nat) :
    RestHeadLockedS2H cert s n (2 * k) ↔ B5F.RestHeadLockedS2 cert s n k := Iff.rfl

/-- The parameterization pin (the pair head-lock): same definitional pin. -/
theorem pairHeadLockedS2H_h (cert : List (List Bool)) (s n k : Nat) :
    PairHeadLockedS2H cert s n (2 * k) ↔ B5F.PairHeadLockedS2 cert s n k := Iff.rfl

/-- **THE COMPOSITION BRIDGE, ARBITRARY-HEAD FORM (PROVEN,
`B5F.pairHeadLockedS2_of_parts`'s H-analogue):** the two hypothesis-forms
compose into the pair head-lock — the repairing gate's lock (D2′) plus
the tail gates' lock (D1′) give every gate of every (F)-pair the lock,
at ANY certified head h. -/
theorem pairHeadLockedS2H_of_parts (cert : List (List Bool)) (s n h : Nat)
    (hrest : RestHeadLockedS2H cert s n h) (hrep : TailHeadLockedS2H cert s n h) :
    PairHeadLockedS2H cert s n h := by
  intro g rest hsize hF gg hgg
  have hgg' : gg ∈ g :: rest.gates := hgg
  rcases List.mem_cons.mp hgg' with hfl | hgg''
  · rw [hfl]
    exact hrep g rest hsize hF
  · exact hrest rest hsize gg hgg''

/-! #### THE S2 PINFRONTIER ANALOGUE: pinDepthOf-gate / gatePinFrontierOf

Block5e's pinning-frontier block (`pinDepthOf` pins LITERALS of DNF
terms) at S2 reads WIRE SUPPORTS: a rich gate "pins" depth by READING a
wire (`B5F.gateMaxWire` — the rows' own side-by-side reading note). The
one-number datum is the same shape: the deepest read, maxed over the
rung's recorded cover circuits. -/

/-- **THE S2 PINDEPTHOF-GATE** (FILTERS, computable): the deepest wire a
single gate reads — the S2 pinDepthOf analogue, pinned to `B5F.gateMaxWire`
(definitional; the rows' `gateMaxWire` column re-derives exactly this). -/
def pinDepthOfGate (g : MidRich) : Nat := gateMaxWire g

/-- The pin: `pinDepthOfGate` IS `B5F.gateMaxWire` (definitional). -/
theorem pinDepthOfGate_eq (g : MidRich) : pinDepthOfGate g = gateMaxWire g := rfl

/-- The foldr-max monotonicity half (PROVEN): a foldr-max frontier below
h forces EVERY member below h. -/
theorem foldr_max_lt : ∀ (ws : List Nat) (h : Nat), ws.foldr Nat.max 0 < h →
    ∀ w ∈ ws, w < h := by
  intro ws h
  induction ws with
  | nil => intro _ w hw; cases hw
  | cons x xs ih =>
    intro hlt w hw
    rw [List.mem_cons] at hw
    rw [List.foldr_cons] at hlt
    cases hw with
    | inl hw' =>
      rw [hw']
      exact Nat.lt_of_le_of_lt (Nat.le_max_left x (xs.foldr Nat.max 0)) hlt
    | inr hw' =>
      have hxs : xs.foldr Nat.max 0 < h :=
        Nat.lt_of_le_of_lt (Nat.le_max_right x (xs.foldr Nat.max 0)) hlt
      exact ih hxs w hw'

/-- The max bound (PROVEN, core-only): `Nat.max a b < c` when both
components are below c. -/
theorem nat_max_lt (a b c : Nat) (ha : a < c) (hb : b < c) : Nat.max a b < c := by
  have hmax : Nat.max a b = if a ≤ b then b else a := Nat.max_def
  rw [hmax]
  split
  · exact hb
  · exact ha

/-- The foldr-max characterization half (PROVEN): h positive and every
member below h forces the foldr-max frontier below h. -/
theorem foldr_max_lt_of_forall : ∀ (ws : List Nat) (h : Nat), 0 < h →
    (∀ w ∈ ws, w < h) → ws.foldr Nat.max 0 < h := by
  intro ws h hpos
  induction ws with
  | nil => intro _; exact hpos
  | cons x xs ih =>
    intro hall
    rw [List.foldr_cons]
    have hx : x < h := hall x (by simp)
    have hxs : xs.foldr Nat.max 0 < h :=
      ih (fun w hw => hall w (by rw [List.mem_cons]; exact Or.inr hw))
    exact nat_max_lt x (xs.foldr Nat.max 0) h hx hxs

/-- The foldr-max domination (PROVEN): every member sits at or below the
foldr-max frontier — the one-number datum's lower direction. -/
theorem foldr_max_ge : ∀ (ws : List Nat) (w : Nat), w ∈ ws → w ≤ ws.foldr Nat.max 0 := by
  intro ws
  induction ws with
  | nil => intro w hw; cases hw
  | cons x xs ih =>
    intro w hw
    rw [List.mem_cons] at hw
    rw [List.foldr_cons]
    cases hw with
    | inl hw' =>
      rw [hw']
      exact Nat.le_max_left x (xs.foldr Nat.max 0)
    | inr hw' =>
      exact Nat.le_trans (ih w hw') (Nat.le_max_right x (xs.foldr Nat.max 0))

/-- **THE ONE-NUMBER BRIDGE (PROVEN):** at a positive certified head h,
the S2 head-lock is EXACTLY the deepest-wire one-number form — a gate is
head-locked at h iff its deepest read is below h. This is the S2
`HeadLockedAt` ↔ `pinDepthOf` bridge (`B5E`'s head-lock/one-number
correspondence) at the rich measure. -/
theorem headLockedS2_iff_maxWire {h n : Nat} {g : MidRich} (hpos : 0 < h) :
    HeadLockedAtS2 h n g ↔ gateMaxWire g < h := by
  constructor
  · intro hlock
    have hall : ∀ w ∈ g.wires, w < h := hlock
    exact foldr_max_lt_of_forall g.wires h hpos hall
  · intro hmx w hw
    exact foldr_max_lt g.wires h hmx w hw

/-- The frontier over a rung's recorded cover circuits (FILTERS,
computable): the deepest wire any recorded gate reads — the definitional
content of "<the deepest wire any recorded cover gate reads>", the S2
analogue of `B5E.pinFrontierOf`. -/
def gatePinFrontierOf (covers : List (List MidRich)) : Nat :=
  (covers.flatten.map gateMaxWire).foldr Nat.max 0

/-- The frontier dominates every recorded gate's deepest read (PROVEN) —
the frontier is an honest max. -/
theorem gateMaxWire_le_frontier {covers : List (List MidRich)} {gs : List MidRich}
    {g : MidRich} (hgs : gs ∈ covers) (hg : g ∈ gs) :
    gateMaxWire g ≤ gatePinFrontierOf covers := by
  have hmem : gateMaxWire g ∈ covers.flatten.map gateMaxWire :=
    List.mem_map.mpr ⟨g, List.mem_flatten.mpr ⟨gs, hgs, hg⟩, rfl⟩
  exact foldr_max_ge _ _ hmem

/-- THE OPEN SLOT (FILTERS): the rung's recorded cover circuits, as
recorded in S2PLACE's bank (record/data/s2_placement.json — the
per-cover gate lists). NOT populated in this artifact — `gatePinFrontier`
consumes this slot and reads 0 until the S2PLACE rows are loaded. -/
def witnessGateCoversS2 (_n _s : Nat) : List (List MidRich) := []

/-- **gatePinFrontier (FILTERS-level):** the deepest wire any recorded
cover gate reads at the rung (n, s) — the S2PLACE one-number datum.
OBSERVED VALUES across the 6 toy rungs (P_gate_deepest_wire_read):
2 (n = 6, s = 1), 2 (n = 6, s = 2), 2 (n = 6, s = 3), 2 (n = 8, s = 1),
7 (n = 8, s = 2), 7 (n = 8, s = 3) — with two_k_deep = 2, 2, 2, 2, 6, 6.
THE HONESTY NOTE: NO GROWTH LAW IS STATED. The only candidate forms
banked are the TWO one-number candidates below (`D1S2Law_full`,
`D1S2Law_escape`), which are candidates, not theorems. -/
def gatePinFrontier (n s : Nat) : Nat := gatePinFrontierOf (witnessGateCoversS2 n s)

/-- The gate's placement class at the tip depth k — LOCKED (FILTERS,
computable): the gate's deepest read is strictly inside the head
(`max_wire < 2k`; the S2PLACE `locked_at_2k` classification). -/
def gateLockedAt2k (k : Nat) (g : MidRich) : Prop := gateMaxWire g < 2 * k

/-- The gate's placement class at the tip depth k — BOUNDARY (FILTERS,
computable): the gate's deepest read lands exactly ON the tip's depth
(`max_wire == 2k`; the S2PLACE boundary classification — the n = 6 rows
and n = 8 s = 1 have boundary gates 1–4 and no escape gates). -/
def gateBoundaryAt2k (k : Nat) (g : MidRich) : Prop := gateMaxWire g = 2 * k

/-- The gate's placement class at the tip depth k — BEYOND-TIP / ESCAPE
(FILTERS, computable): the gate reads PAST the tip's depth
(`max_wire > 2k`; the S2PLACE escape classification — realized ONLY at
n = 8 s = 2, 3, escape_gate_count = 1, the step-9 gate `B5F.escapeGate`). -/
def gateEscapeAt2k (k : Nat) (g : MidRich) : Prop := 2 * k < gateMaxWire g

/-- The classification trichotomy (PROVEN): every gate lands in exactly
one of the three S2PLACE classes at every depth k. -/
theorem gateClass_trichotomy (k : Nat) (g : MidRich) :
    gateLockedAt2k k g ∨ gateBoundaryAt2k k g ∨ gateEscapeAt2k k g := by
  rcases Nat.lt_trichotomy (gateMaxWire g) (2 * k) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **THE ONE-NUMBER CLASS BRIDGE (PROVEN):** at a positive tip depth k,
the head-lock at `2 * k` is EXACTLY the LOCKED class — the depth-conditional
placement datum reads off the one number `gateMaxWire g` against `2 * k`.
(The `0 < k` side condition is the h = 0 corner: the empty-wires gate
locks vacuously at h = 0.) -/
theorem headLockedS2_iff_class (k n : Nat) (g : MidRich) (hk : 0 < k) :
    HeadLockedAtS2 (2 * k) n g ↔ gateLockedAt2k k g :=
  headLockedS2_iff_maxWire (by omega)

/-- **THE ESCAPE EXHIBIT, CLASSIFIED (PROVEN):** the banked escape gate
(`B5F.escapeGate`, the n = 8 step-9 cover gate over wires `[1, 7]`) lands
in the ESCAPE class at the tip depth k_deep = 3 (max_wire 7 > 2k_deep 6)
— the beyond-tip structure realized at depth 3, matching S2PLACE's
`escape_gate_count = 1` at n = 8 s = 2, 3 with
`matches_lean_escapeGate = true`. -/
theorem escapeGate_class_escape : gateEscapeAt2k 3 escapeGate := by
  unfold gateEscapeAt2k
  rw [escapeGate_maxWire]
  omega

/-- **THE ESCAPE KILLS THE SINGLE-HEAD DATUM (PROVEN):** if some (F)-pair
contains a gate whose deepest read is at or past the certified head h
(h positive), then the rung-wide pair head-lock at h is FALSIFIED — no
composition of per-pair data can restore a single head h that must serve
that pair. This is the proven half of the beyond-tip structure: at
n = 8 s = 2, 3 the escape gate (max_wire 7) excludes EVERY h ≤ 6 =
2k_deep by the head's own form (S2PLACE's verdict_escape_reading = NO at
those rungs). -/
theorem pairHeadLockedS2H_killed_by_escape (cert : List (List Bool)) (s n h : Nat)
    (hpos : 0 < h)
    (hesc : ∃ (g : MidRich) (rest : Ac0Rich), richSize rest = s ∧
      defPairF3 cert s g rest ∧
      ∃ gg ∈ (pairCirc g rest).gates, h ≤ gateMaxWire gg) :
    ¬ PairHeadLockedS2H cert s n h := by
  intro hlock
  obtain ⟨g, rest, hsize, hF, gg, hgg, hmx⟩ := hesc
  have hlt : gateMaxWire gg < h :=
    (headLockedS2_iff_maxWire hpos).mp (hlock g rest hsize hF gg hgg)
  omega

/-! #### THE S2 ONE-NUMBER CANDIDATES (BOTH stated; NO clean law invented)

S2PLACE's discharge reading answers TWO questions per rung, and the data
keep them apart — so the candidates are banked as TWO, mirroring the
S0 trajectory's honesty (`B5E.D1OneNumberLaw` was banked as ONE candidate
only because the S0 rows did not split the structures; the S2 rows DO):

- the **FULL reading** (candidate law A): does the depth-conditional
  datum at `2 * k` reduce to the one-number form `P < 2 * k`? — the S0
  mirror (`B5E.D1OneNumberLaw`'s form) at the rich measure. The rows
  answer the underlying discharge question NO at all 6 rungs
  (h_min = P + 1 > 2k_deep everywhere).
- the **ESCAPE reading** (candidate law B): the S2-SPECIFIC split — in
  the BOUNDARY regime (frontier at or inside the tip: max_wire ≤ 2k_deep)
  the datum would still reduce to the one-number form, and the
  falsification is "one head short" (h_min = 2k_deep + 1); in the
  BEYOND-TIP regime the datum is excluded by NO certified head ≤ 2k_deep
  by the head's own form (PROVEN above:
  `pairHeadLockedS2H_killed_by_escape`) and NO candidate law is stated —
  the escape is priced, not law'd.

BOTH are FILTERS-level candidates (stated, NOT proven), consuming the
`witnessGateCoversS2` slot. The rows' per-rung readings carried: at n = 6
(s = 1, 2, 3) and n = 8 s = 1 the BOUNDARY structure holds (P = 2 =
2k_deep, escape_gate_count = 0, verdict_escape_reading = "YES (vacuous)")
and the full reading is falsified by the boundary gates alone; at
n = 8 s = 2, 3 the ESCAPE is REALIZED (P = 7 > 6, escape_gate_count = 1,
verdict_escape_reading = NO) and both readings fail. -/

/-- **CANDIDATE LAW A — THE FULL READING (FILTERS; stated, NOT proven; the
S0 mirror):** the depth-conditional S2 datum at `2 * k` reduces to the
one-number form `P < 2 * k` (`B5E.D1OneNumberLaw`'s form, at the rich
measure over the recorded cover circuits). Meaningful once the
`witnessGateCoversS2` slot is populated from S2PLACE's bank. -/
def D1S2Law_full (cert : List (List Bool)) (s n : Nat) : Prop :=
  ∀ k : Nat, PairHeadLockedS2H cert s n (2 * k) ↔ gatePinFrontier n s < 2 * k

/-- **CANDIDATE LAW B — THE ESCAPE READING (FILTERS; stated, NOT proven;
the S2-specific split):** in the BOUNDARY regime (the frontier at or
inside the tip, `P ≤ 2 * k_deep`) the datum reduces to the one-number
form; the BEYOND-TIP regime is left to the PROVEN exclusion
(`pairHeadLockedS2H_killed_by_escape`) with no candidate law — the
escape is priced, not law'd. At the four boundary rungs (n = 6 all,
n = 8 s = 1) the antecedent holds and the datum is falsified by exactly
one head (P = 2 = 2k_deep, h_min = 3); at n = 8 s = 2, 3 the antecedent
FAILS (P = 7 > 6) and law B says nothing. -/
def D1S2Law_escape (cert : List (List Bool)) (s n k_deep : Nat) : Prop :=
  gatePinFrontier n s ≤ 2 * k_deep →
    (PairHeadLockedS2H cert s n (2 * k_deep) ↔ gatePinFrontier n s < 2 * k_deep)

/-! ### 4. THE BATCH-ESCAPE'S S2 ANALOGUE: the per-pair data form

`B5E.batchF_of_pairwiseData`'s structure, mirrored at S2: the batch
(F)-condition's point-existential sits INSIDE the per-pair quantifier, so
the consumed datum is PER-PAIR — for each (F)-pair, SOME OFF batch point
+ SOME ON tip + SOME head witness locking THAT PAIR'S terms. **No single
head must exclude the rung-wide frontier** — this is the honest escape
candidate from S2PLACE's single-head falsification. -/

/-- **THE PER-PAIR DATA FORM (the batch-escape's S2 hypothesis):** for
each (F)-pair `(g, rest)`: some OFF batch point p, some ON tip a ∈ cert,
and SOME head witness h (the pair's OWN certified head — possibly varying
with the pair) at which (i) p agrees with a on the first h bits (the
head-agreement datum, the getD form the S2 transfer consumes) and (ii)
EVERY gate of the pair `g :::: rest` is head-locked at h.

THE HONEST STATUS: this is a HYPOTHESIS-form (the datum empirical). The
S2PLACE rows read the SINGLE-head question (one h serving all recorded
cover gates) and answer NO at every rung; the PER-PAIR question — do
per-pair (point, head) witnesses exist at the rungs where the one-point
precondition fails — is NOT answered by the rows (the rows sample
loop-generated covers, a sample of the (F)-pairs), so the batch-escape's
S2 realizability is OPEN. CAVEAT (the B5D wrinkle, still binding):
this form discharges only the (F)-condition's shape; constructing the
batch itself (`BatchNewS2`'s freshness/separation for the collected
points) remains a SEPARATE obligation — the per-pair witnesses' points
need not be mutually fresh/separable, and `selAC0Batch_of_selAC0` does
not run backwards. -/
def PairwiseDataS2 (cert : List (List Bool)) (s n : Nat) (batch : List (List Bool)) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    ∃ p ∈ batch, satOfBits p = false ∧ ∃ a ∈ cert, satOfBits a = true ∧ ∃ h : Nat,
      (∀ i : Nat, i < h → p.getD i false = a.getD i false) ∧
      ∀ gg ∈ (pairCirc g rest).gates, HeadLockedAtS2 h n gg

/-- **THE BATCH-ESCAPE BRIDGE (PROVEN, `B5E.batchF_of_pairwiseData`'s S2
analogue):** the per-pair data form implies the S2 batch (F)-condition —
each (F)-pair gets its own (point, tip, head) witness, and the S2
misclassification transfer (`B5F.misclassR_of_pairLock`) errs that pair
on that point. THE VERDICT (mirroring Block5e's): the batch form DOES
structurally evade the single-head lock at the (F)-condition level — the
one-point form's precondition (`B5F.selAC0_dataMatched`: one entering
point + one certified head serving ALL pairs) is strictly stronger;
whether per-pair witnesses EXIST at the falsified rungs is the open
empirical question, and the batch construction obligation is separate. -/
theorem batchF3_of_pairwiseData (cert : List (List Bool)) (s n : Nat)
    (batch : List (List Bool)) (hpair : PairwiseDataS2 cert s n batch) :
    defPairF3Batch cert s batch := by
  intro g rest hsize hF
  obtain ⟨p, hpb, hoff, a, ha, haT, h, hagree, hlock⟩ := hpair g rest hsize hF
  exact ⟨p, hpb, B5F.misclassR_of_pairLock cert s p a g rest h ha haT hoff hagree hlock hF⟩

/-- **THE SINGLE-HEAD CONTRAST (PROVEN):** the k-form of the batch
bridge — the rung-wide pair head-lock `B5F.PairHeadLockedS2` at `2 * k`
serving ALL pairs, with the per-pair (point, tip) data carrying only the
OFF point, the ON tip, and the head-agreement at `2 * k`. This is the
STRONGER precondition: one head `2 * k` must lock every (F)-pair's
gates — exactly the form the S2PLACE rows FALSIFY at every sampled k
(h_min = P + 1 > 2k_deep at all 6 rungs, with the beyond-tip escape
realized at n = 8 s = 2, 3). The contrast with `batchF3_of_pairwiseData`
IS the batch-escape's S2 status: per-pair heads evade the falsified
single-head form; whether they exist is open. -/
theorem batchF3_of_pairwiseData_k (cert : List (List Bool)) (s n k : Nat)
    (batch : List (List Bool))
    (hpair : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest →
      ∃ p ∈ batch, satOfBits p = false ∧ ∃ a ∈ cert, satOfBits a = true ∧
        ∀ i : Nat, i < 2 * k → p.getD i false = a.getD i false)
    (hlock : PairHeadLockedS2 cert s n k) :
    defPairF3Batch cert s batch := by
  intro g rest hsize hF
  obtain ⟨p, hpb, hoff, a, ha, haT, hagree⟩ := hpair g rest hsize hF
  refine ⟨p, hpb, B5F.misclassR_of_pairLock cert s p a g rest (2 * k) ha haT hoff
    hagree ?_ hF⟩
  intro gg hgg i hi
  exact hlock g rest hsize hF gg hgg i hi

/-! ### 5. THE S2 CONDITIONAL CLOSURES: the batch step + the batch
conditional (mirroring `B5C.certInvC_extend_batch` /
`B5D.trackInvC_all_batch_conditional`) + the wrappers -/

/-- **THE S2 BATCH STEP (CLOSED given the batch selection, `B5C.certInvC_extend_batch`'s
S2 analogue):** the same wiring as the one-point step
(`B5F.certInvAC0_extend`), extended across a batch — uniformity from
`BatchNewS2`'s length clause, separation via `B5C.mutuallySep_append_batch`
(kernel-checked, reused verbatim), resistance via the dichotomy
`B5F.defeats3_or_witness3` with the decomposition `B5F.rich_decomp`: the
old certificate witnesses the erring circuits, the batch (F)-condition
kills the defeating pairs. -/
theorem certInvAC0_extend_batch (cert : List (List Bool)) (s w n : Nat)
    (batch : List (List Bool))
    (hcert : B5F.CertInvAC0 s w n cert) (hbat : BatchNewS2 cert n batch)
    (hF : defPairF3Batch cert s batch) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ batch) := by
  refine ⟨?_, B5C.mutuallySep_append_batch cert hcert.2.1 batch hbat.2.2 hbat.2.1, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · exact (hbat.1 a ha).1
  · unfold ResistsRich
    intro c hsize _hsupp _hwidth
    obtain ⟨g, rest, hceq, hrestsize⟩ := B5F.rich_decomp c s hsize
    subst hceq
    rcases B5F.defeats3_or_witness3 cert (Ac0Rich.mk (g :: rest.gates)) with hcor | ⟨a, ha, hne⟩
    · obtain ⟨p, hp, hne⟩ := hF g rest hrestsize ⟨hrestsize, hcor⟩
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hne⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-- The batch step in `TrackInvAC0`'s own terms. -/
theorem trackInvAC0_step_batch (cert : List (List Bool)) (s w n : Nat)
    (batch : List (List Bool))
    (hcert : B5F.CertInvAC0 s w n cert) (hbat : BatchNewS2 cert n batch)
    (hF : defPairF3Batch cert s batch) : TrackInvAC0 (s + 1) :=
  ⟨w, n, cert ++ batch, certInvAC0_extend_batch cert s w n batch hcert hbat hF⟩

/-- **THE BATCH CONDITIONAL CLOSURE (PROVEN, zero sorries,
`B5D.trackInvC_all_batch_conditional`'s S2 analogue):** given the batch
selection hypothesis `SelAC0Batch`, the S2 invariant holds at EVERY rung
— the honest multi-point shape, wired through the batch step. Same
induction: base from the banked `B5F.trackInvAC0_zero` (A5 at w = 1,
n = 8), step from the certificate plus the batch plus the batch
(F)-condition. The theorem's value is exactly that the batch selection
argument instantiates `hsel`; nothing here discharges it (the S2PLACE
rows falsify the single-head placement datum at all 6 rungs; the
per-pair realizability is open). -/
theorem trackInvAC0Batch_conditional (hsel : SelAC0Batch) : ∀ s : Nat, TrackInvAC0 s := by
  intro s
  induction s with
  | zero => exact B5F.trackInvAC0_zero
  | succ s ih =>
    obtain ⟨w, n, cert, hcert⟩ := ih
    obtain ⟨batch, hbat, hF⟩ := hsel s w n cert hcert
    exact trackInvAC0_step_batch cert s w n batch hcert hbat hF

/-- **THE BATCH VARIANT FROM ONE (PROVEN):** the batch closure with the
induction started at the banked base `B5F.trackInvAC0_one` (A5 at rung 1,
from BridgeAc0R's banked consumption) — the 0-case is not needed here. -/
theorem trackInvAC0Batch_from_one_conditional (hsel : SelAC0Batch) :
    ∀ s : Nat, 1 ≤ s → TrackInvAC0 s := by
  have step : ∀ s : Nat, TrackInvAC0 s → TrackInvAC0 (s + 1) := by
    intro s ih
    obtain ⟨w, n, cert, hcert⟩ := ih
    obtain ⟨batch, hbat, hF⟩ := hsel s w n cert hcert
    exact trackInvAC0_step_batch cert s w n batch hcert hbat hF
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact B5F.trackInvAC0_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-! #### The data-matched batch wrappers (the hypothesis-forms' assembly) -/

set_option linter.unusedVariables false in
/-- **THE DATA-MATCHED BATCH WRAPPER, PER-PAIR-HEAD FORM (PROVEN):** the
batch selection obligation's condition at an instance, exactly in the
data-matched shape: the batch data (`BatchNewS2`) + the per-pair data
form (`PairwiseDataS2` — each (F)-pair served by ITS OWN OFF batch
point, ON tip, and certified head witness). The conclusion is EXACTLY
the batch instance `SelAC0Batch` consumes at `(cert, s, w, n)`. The
per-pair head is the batch-escape's form: no single head must serve the
rung-wide frontier. -/

theorem selAC0Batch_dataMatched (cert : List (List Bool)) (s w n : Nat)
    (batch : List (List Bool))
    (hcert : B5F.CertInvAC0 s w n cert) (hbat : BatchNewS2 cert n batch)
    (hpair : PairwiseDataS2 cert s n batch) :
    ∃ batch' : List (List Bool), BatchNewS2 cert n batch' ∧ defPairF3Batch cert s batch' :=
  ⟨batch, hbat, batchF3_of_pairwiseData cert s n batch hpair⟩

set_option linter.unusedVariables false in
/-- **THE DATA-MATCHED BATCH WRAPPER, SINGLE-HEAD k-FORM (PROVEN):** the
same wrapper at the data's own parameterization — the certified head is
the tower tip's depth `2 * k`, the pair head-lock is the rung-wide
HYPOTHESIS-form `B5F.PairHeadLockedS2` (one head serving ALL pairs), and
the per-pair (point, tip) data carry the OFF point, the ON tip, and the
head-agreement at 2k. THE ROWS' FALSIFICATION carried: the rung-wide
lock is falsified at every sampled k at all 6 rungs (h_min = P + 1 >
2k_deep everywhere; the beyond-tip escape realized at n = 8 s = 2, 3) —
the wrapper's form EXCLUDES the escape-reading gates by construction
(they cannot satisfy the lock), which is the honest dodge the pricing
demands: priced, not discharged. The per-pair-head wrapper above is the
escape candidate. -/

theorem selAC0Batch_dataMatched_k (cert : List (List Bool)) (s w n k : Nat)
    (batch : List (List Bool))
    (hcert : B5F.CertInvAC0 s w n cert) (hbat : BatchNewS2 cert n batch)
    (hpair : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest →
      ∃ p ∈ batch, satOfBits p = false ∧ ∃ a ∈ cert, satOfBits a = true ∧
        ∀ i : Nat, i < 2 * k → p.getD i false = a.getD i false)
    (hlock : PairHeadLockedS2 cert s n k) :
    ∃ batch' : List (List Bool), BatchNewS2 cert n batch' ∧ defPairF3Batch cert s batch' :=
  ⟨batch, hbat, batchF3_of_pairwiseData_k cert s n k batch hpair hlock⟩

/-! ### 6. THE HONESTY LEDGER (what closed, what is named, what the rows
say) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the S2 batch machinery: `BatchNewS2` (Block5d's `BatchNew` verbatim at
  S2) and `defPairF3Batch` (the batch (F)-condition — the point-
  existential INSIDE the per-pair quantifier);
- the batch packaging and the singleton reduction: `SelAC0Batch`,
  `selAC0Batch_iff_closure`, `selAC0Batch_elim`, and
  `selAC0Batch_of_selAC0 : SelAC0 → SelAC0Batch` (singleton batch via
  `Step.offSeparated_of_ne`; the converse reduction fails — carried);
- the placement reformulation: the arbitrary-certified-head
  HYPOTHESIS-forms `TailHeadLockedS2H` / `RestHeadLockedS2H` /
  `PairHeadLockedS2H`, each pinned DEFINITIONALLY to its B5F 2k-form
  (`tailHeadLockedS2H_h` / `restHeadLockedS2H_h` / `pairHeadLockedS2H_h`,
  all Iff.rfl — generalization, NOT weakening), plus the composition
  bridge `pairHeadLockedS2H_of_parts`;
- the S2 pinFrontier analogue: `pinDepthOfGate` (pinned to
  `B5F.gateMaxWire`), the foldr-max lemmas (`foldr_max_lt`,
  `foldr_max_lt_of_forall`, `foldr_max_ge`), the one-number bridge
  `headLockedS2_iff_maxWire` (head-lock at h ⇔ deepest read < h, for
  h > 0), `gatePinFrontierOf` + `gateMaxWire_le_frontier`, the
  `witnessGateCoversS2` slot + `gatePinFrontier`;
- the S2PLACE classification: `gateLockedAt2k` / `gateBoundaryAt2k` /
  `gateEscapeAt2k`, the proven trichotomy `gateClass_trichotomy`, the
  proven class bridge `headLockedS2_iff_class`, the escape exhibit
  `escapeGate_class_escape` (the banked gate lands in the ESCAPE class at
  k_deep = 3), and the proven kill `pairHeadLockedS2H_killed_by_escape`
  (a beyond-tip gate in some (F)-pair falsifies the rung-wide lock at
  every positive h ≤ its deepest read);
- the batch-escape's S2 analogue: `PairwiseDataS2` (the per-pair data
  form — per-pair OFF point + ON tip + PER-PAIR head witness), the
  proven bridge `batchF3_of_pairwiseData`, and the single-head contrast
  `batchF3_of_pairwiseData_k`;
- the S2 conditional closures: `certInvAC0_extend_batch`,
  `trackInvAC0_step_batch`, `trackInvAC0Batch_conditional`,
  `trackInvAC0Batch_from_one_conditional` (from the banked bases
  `B5F.trackInvAC0_zero` / `B5F.trackInvAC0_one`), and the data-matched
  batch wrappers `selAC0Batch_dataMatched` / `selAC0Batch_dataMatched_k`.

**THE S2 PINFRONTIER CANDIDATE'S FORM (BOTH banked, NO clean law):**
candidate law A — the FULL reading, the S0 mirror (`D1S2Law_full`):
`PairHeadLockedS2H cert s n (2 * k) ↔ gatePinFrontier n s < 2 * k` for
every k; candidate law B — the ESCAPE reading, the S2-specific split
(`D1S2Law_escape`): in the BOUNDARY regime (P ≤ 2k_deep) the datum
reduces to the one-number form, while the BEYOND-TIP regime is left to
the PROVEN exclusion (`pairHeadLockedS2H_killed_by_escape`) — priced,
not law'd. The rows' readings carried: the full discharge question is NO
at all 6 rungs (h_min = P + 1 > 2k_deep everywhere: P = 2 = 2k_deep at
n = 6 s = 1, 2, 3 and n = 8 s = 1 — boundary; P = 7 > 6 at n = 8 s = 2, 3
— beyond-tip); the escape reading is YES only vacuously at the four
boundary rungs and NO at n = 8 s = 2, 3.

**THE BATCH-ESCAPE'S S2 STATUS:** banked in the precise form — the batch
(F)-condition's point-existential sits INSIDE the per-pair quantifier
(`defPairF3Batch`), so the consumed datum is PER-PAIR (`PairwiseDataS2`:
for each (F)-pair, some OFF batch point + some ON tip + SOME head
witness locking THAT pair's terms at THAT pair's own head); the proven
bridge `batchF3_of_pairwiseData` shows the batch form structurally
EVADES the single-head lock at the (F)-condition level — the one-point
form's precondition (`B5F.selAC0_dataMatched`) is strictly stronger, and
no single head must exclude the rung-wide frontier. NOT discharged: (a)
whether per-pair (point, head) witnesses EXIST at the falsified rungs —
the S2PLACE rows read the single-head question only; (b) the
`BatchNewS2` construction obligation for the collected points (the B5D
wrinkle — the per-pair witnesses' points need not be mutually
fresh/separable; `selAC0Batch_of_selAC0` does not run backwards). The
single-head contrast `batchF3_of_pairwiseData_k` banks the stronger form
the rows falsify, so the escape is measured against its exact
falsification.

**THE CIRCLE IS UNCHANGED.** Toy-and-filter work only; every schema,
measure, predicate and datum above is a FILTER on the receipts and the
rows, never a claim about SAT or circuits. All placement helpers are
HYPOTHESES (the datum empirical; the S2PLACE falsifications carried in
their docs; the generalization to the arbitrary head h pinned
definitionally to the banked 2k-forms, so NO statement is weakened).
The census gate is OPEN and the rows are its first tier; the discharge
of the selection obligation remains open. **NO P = NP claim and NO
P != NP claim anywhere. NO P vs NP claim anywhere.**
-/

end B5I
