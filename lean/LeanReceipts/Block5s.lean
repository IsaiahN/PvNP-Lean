import LeanReceipts.Statement
import LeanReceipts.Block5c
import LeanReceipts.Block5d
import LeanReceipts.Block5f
import LeanReceipts.Block5g
import LeanReceipts.Block5p
import LeanReceipts.Block5q2
import LeanReceipts.Block5r
import Mathlib.Tactic

/-!
# B5S / STEP-5 ASSEMBLY SKELETON — THE ∀n FORMALIZATION'S STRUCTURE, PRE-DRAFTED

The lean-prep session for the step-5 assembly: the gated assembly's SKELETON,
so that when the frontier's pieces land (the four selection hypotheses'
discharges) the final assembly is a FILL-IN. This is a NEW file: nothing
existing is touched.

## §A. WHAT IS PRE-DRAFTED (the three deliverables)

1. **THE UNIFIED ∀-FORM** (`TrackInvComposed` + `trackInvComposed_all`): the
   four strata's conditional closures COMPOSED — each stratum's ∀s closure
   fired from its own selection hypothesis (`B5D.SelC` / `B5F.SelAC0` /
   `B5G.SelD4` / `B5Q2.SelDag`), the composed invariant the CONJUNCTION of
   the strata's window forms at the shared rung index `s`, mirroring
   Block5r's `CertInvComposed`'s conjunction shape at the invariant level.
   THE HONEST FORM: the per-stratum invariants are DIFFERENT predicates over
   DIFFERENT window shapes (`TrackInvC` binds `n`, `cert`; `TrackInvAC0`
   binds `w`, `n`, `cert`; `TrackInvD4` binds `b`, `w`, `n`, `cert`;
   `TrackInvDag` binds `w`, `n`, `cert`) — the assembly does NOT merge them
   into one shared window and does NOT claim a single certificate carrying
   all four. The assembly's pin (`trackInvComposed_eq_conj`) is
   definitional: the unified form adds NOTHING beyond the four per-stratum
   closures — exactly as `certInvComposed_eq_conj` pinned the certificate
   level.
2. **THE SCHEMA FORM** (`DemonstratedWindows` + `schema_receipts`): the
   per-window receipts' ledger — the pipeline's per-window banking is the
   τ-edges' Lean receipts banked in `LeanReceipts.ReceiptTau14` /
   `ReceiptTau12` / `ReceiptTau10`, carried as the list of their τ values.
   THE HONEST SHAPE: the demonstrated form is the FINITE ledger; the uniform
   claim (a banked receipt at EVERY window) is NOT stated anywhere, and the
   distinction is pinned kernel-checked (`schema_not_uniform`).
3. **THE STRATA CHAIN** (`certInvAC0_of_certInvC`, `certInvD4_of_certInvAC0`,
   the composed `certInvD4_of_certInvC` / `certInvD4B_of_certInvC`, and the
   window-level chains `trackInvAC0_of_trackInvC` /
   `trackInvD4_of_trackInvAC0` / `trackInvD4_of_trackInvC`): the banked
   transports CHAINED at the certificate level — `resistsC → resistsRich →
   resistsD4` — so the S0 receipt's certificate transports UP the strata.
   THE HONEST RE-PRICING: the S0→S2 transport is NOT parameter-matching —
   the S0 resistance is consumed at the re-priced budget `s * 2^w` terms
   (the flattening's cost, BridgeAc0R's form). THE CHAIN'S MISSING LINK,
   NAMED: no banked transport carries the S2 resistance into the DAG class's
   resistance (`B5Q2.ResistsDag`) — the sharing's measure divergence — named
   as the hypothesis-shaped obligation `ResistsDag_of_ResistsRichObl` /
   `ResistsDag_of_ResistsCObl`, never claimed; what DOES chain into the DAG
   at rung 1 is banked (`resistsDag_one_of_resistsRich`, riding Block5q2's
   own leaf-form proof pattern, with the ON-point load made explicit).

## §B. THE ASSEMBLY'S REMAINING FILLS (what the frontier's pieces supply)

- the four selection hypotheses' DISCHARGES (`SelC`, `SelAC0`, `SelD4`,
  `SelDag`) — each a carried open item in its own block (Block5d's step-2,
  Block5f's census-gated discharge, Block5g's depth-4 census, Block5q2's
  Route B); nothing here discharges any of them;
- the DAG stratum's chain link (`ResistsDag_of_ResistsRichObl`) — a data
  question, priced by Block5q2's kernel-checked falsifier
  `dichotomy_half_dies` (the sharing's load is non-vacuous);
- the schema's UNIFORM claim — never stated; the demonstrated ledger only.

## §C. THE HONESTY

Every definition below is a FILTER on the receipts, the rows and the banked
ledger, never a claim about SAT or circuits. Every theorem is kernel-checked
( ZERO sorries in this file ) or a named hypothesis-shaped obligation. The
hypotheses ride exactly as their blocks carry them. **NO P vs NP claim and
NO P != NP claim anywhere.** A rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5S

/-! ### 0. THE STRATA INVENTORY (the banked conditional closures, named) -/

/-- **THE S0 LEG, CONDITIONAL (PROVEN — Block5d's closure, re-banked as the
assembly's leg):** the corrected invariant at EVERY rung, given the selection
hypothesis `B5D.SelC` (never discharged here). -/
theorem trackInvC_all_leg (hselS0 : B5D.SelC) : ∀ s : Nat, Closure.TrackInvC s :=
  B5D.trackInvC_all_conditional hselS0

/-- **THE S0 BATCH LEG, CONDITIONAL (PROVEN — Block5d's batch closure):** the
honest multi-point shape, carried alongside — the batch selection
`B5D.SelCBatch` is NOT reducible to the one-point selection (Block5d banks
only the converse `selCBatch_of_selC`). -/
theorem trackInvC_all_batch_leg (hselBatch : B5D.SelCBatch) :
    ∀ s : Nat, Closure.TrackInvC s :=
  B5D.trackInvC_all_batch_conditional hselBatch

/-- **THE S2 LEG, CONDITIONAL (PROVEN — Block5f's closure):** the S2
invariant at EVERY rung, given `B5F.SelAC0`. -/
theorem trackInvAC0_all_leg (hselS2 : B5F.SelAC0) : ∀ s : Nat, B5F.TrackInvAC0 s :=
  B5F.trackInvAC0_all_conditional hselS2

/-- **THE D4 LEG, CONDITIONAL (PROVEN — Block5g's closure):** the D4
invariant at EVERY rung, given `B5G.SelD4`. -/
theorem trackInvD4_all_leg (hselD4 : B5G.SelD4) : ∀ s : Nat, B5G.TrackInvD4 s :=
  B5G.trackInvD4_all_conditional hselD4

/-- **THE DAG LEG, CONDITIONAL (PROVEN — Block5q2's closure, LANDED):** the
DAG invariant at EVERY rung, given `B5Q2.SelDag`. -/
theorem trackInvDag_all_leg (hselDag : B5Q2.SelDag) : ∀ s : Nat, B5Q2.TrackInvDag s :=
  B5Q2.trackInvDag_all_conditional hselDag

/-! ### 1. THE UNIFIED ∀-FORM (the four strata's closures composed) -/

/-- **THE UNIFIED TRACK (the assembly's object, the conjunction shape):** the
four strata's window forms CONJUNCTIONED at the shared rung index `s` —
mirroring Block5r's `CertInvComposed`'s conjunction shape at the invariant
level. THE HONEST SCOPE: the four strata's invariants are DIFFERENT
predicates over DIFFERENT window shapes; the assembly does not merge the
windows and does not claim a single certificate carrying all four (the
certificate-level composition over a SHARED certificate is Block5r's
`CertInvComposed`, whose legs are per-class there too). -/
def TrackInvComposed (s : Nat) : Prop :=
  Closure.TrackInvC s ∧ B5F.TrackInvAC0 s ∧ B5G.TrackInvD4 s ∧ B5Q2.TrackInvDag s

/-- **THE ASSEMBLY IS EXACTLY THE CONJUNCTION (PROVEN, definitional — the
`certInvComposed_eq_conj` pin at the track level):** the unified form adds
NOTHING beyond the four per-stratum window forms. -/
theorem trackInvComposed_eq_conj (s : Nat) :
    TrackInvComposed s ↔
      (Closure.TrackInvC s ∧ B5F.TrackInvAC0 s ∧ B5G.TrackInvD4 s ∧
        B5Q2.TrackInvDag s) :=
  Iff.rfl

/-- **THE ASSEMBLY (PROVEN):** the four per-stratum window forms compose into
the unified form at the shared rung — no more. -/
theorem trackInvComposed_assembles {s : Nat} (h0 : Closure.TrackInvC s)
    (h2 : B5F.TrackInvAC0 s) (h4 : B5G.TrackInvD4 s) (hD : B5Q2.TrackInvDag s) :
    TrackInvComposed s :=
  ⟨h0, h2, h4, hD⟩

/-- **THE UNIFIED FORM'S S0 LEG (PROVEN).** -/
theorem trackInvComposed_leg0 {s : Nat} (h : TrackInvComposed s) :
    Closure.TrackInvC s := h.1

/-- **THE UNIFIED FORM'S S2 LEG (PROVEN).** -/
theorem trackInvComposed_leg2 {s : Nat} (h : TrackInvComposed s) :
    B5F.TrackInvAC0 s := h.2.1

/-- **THE UNIFIED FORM'S D4 LEG (PROVEN).** -/
theorem trackInvComposed_leg4 {s : Nat} (h : TrackInvComposed s) :
    B5G.TrackInvD4 s := h.2.2.1

/-- **THE UNIFIED FORM'S DAG LEG (PROVEN).** -/
theorem trackInvComposed_legDag {s : Nat} (h : TrackInvComposed s) :
    B5Q2.TrackInvDag s := h.2.2.2

/-- **THE UNIFIED ∀-FORM (PROVEN — the skeleton's headline, the step-5
assembly's fill-in slot):** given the four strata's selection hypotheses
(each carried UNDISCHARGED from its own block), the composed track holds at
EVERY rung `s`. THE FILL-IN: when the frontier's pieces land — the
selection arguments discharging `SelC` / `SelAC0` / `SelD4` / `SelDag` —
this theorem's hypotheses are discharged one-for-one and the assembly
closes at every `s`; nothing else changes. NO discharge is claimed here. -/
theorem trackInvComposed_all (hselS0 : B5D.SelC) (hselS2 : B5F.SelAC0)
    (hselD4 : B5G.SelD4) (hselDag : B5Q2.SelDag) :
    ∀ s : Nat, TrackInvComposed s := by
  intro s
  exact ⟨B5D.trackInvC_all_conditional hselS0 s,
    B5F.trackInvAC0_all_conditional hselS2 s,
    B5G.trackInvD4_all_conditional hselD4 s,
    B5Q2.trackInvDag_all_conditional hselDag s⟩

/-- **THE FROM-ONE VARIANT (PROVEN):** the same assembly with each stratum's
induction started at its banked rung-1 base (`Closure.trackInvC_one`,
`B5F.trackInvAC0_one`, `B5G.trackInvD4_one`, `B5Q2.trackInvDag_one`) — the
0-case is not needed; all four from-one closures have the same `1 ≤ s` form,
so the assembly is pointwise. -/
theorem trackInvComposed_all_from_one (hselS0 : B5D.SelC) (hselS2 : B5F.SelAC0)
    (hselD4 : B5G.SelD4) (hselDag : B5Q2.SelDag) :
    ∀ s : Nat, 1 ≤ s → TrackInvComposed s := by
  intro s hs
  exact ⟨B5D.trackInvC_all_from_one_conditional hselS0 s hs,
    B5F.trackInvAC0_all_from_one_conditional hselS2 s hs,
    B5G.trackInvD4_all_from_one_conditional hselD4 s hs,
    B5Q2.trackInvDag_all_from_one_conditional hselDag s hs⟩

/-! ### 2. THE SCHEMA FORM (the per-window receipts' ledger — the honest
complement to the uniform ∀-form) -/

/-- **THE DEMONSTRATED WINDOWS' LEDGER (the schema's demonstrated form):**
the pipeline's per-window banking — the τ-edges' Lean receipts banked in
`LeanReceipts.ReceiptTau14` / `LeanReceipts.ReceiptTau12` /
`LeanReceipts.ReceiptTau10` — carried as the list of their τ values. A
LEDGER, not a claim: the receipts' resistance/uniformity content stays in
the receipt files (not imported, not restated here); the schema names the
demonstrated windows and nothing more. -/
def DemonstratedWindows : List Nat := [14, 12, 10]

/-- **THE SCHEMA STATEMENT (PROVEN, the demonstrated form):** the ledger
carries exactly three demonstrated windows — τ = 14, τ = 12, τ = 10 — the
conjunction of the ledger's length and membership facts. This is the
schema's DEMONSTRATED form: a finite list of banked windows, never the
uniform claim. -/
theorem schema_receipts :
    DemonstratedWindows.length = 3 ∧
    DemonstratedWindows = [14, 12, 10] ∧
    14 ∈ DemonstratedWindows ∧ 12 ∈ DemonstratedWindows ∧
    10 ∈ DemonstratedWindows := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩ <;> decide

/-- **THE DEMONSTRATED/UNIFORM DISTINCTION, PINNED (PROVEN):** the
demonstrated ledger is PROPER — some window carries NO banked receipt in
the ledger — so the schema is the demonstrated form, not the uniform claim.
The uniform claim (a banked receipt at every window) is NOT stated anywhere
in this file. -/
theorem schema_not_uniform : ∃ t : Nat, t ∉ DemonstratedWindows :=
  ⟨0, by decide⟩

/-! ### 3. THE STRATA CHAIN (the transports BETWEEN the strata, chained) -/

/-! #### 3a. The banked transports, chained at the certificate level -/

/-- **THE S0→S2 CERTIFICATE CHAIN (PROVEN — BridgeAc0R's banked
`resistsRich_of_resistsC` consumed at the certificate level):** a uniform,
mutually-separated certificate resisting every `s·2^w`-term DNF resists
every rich circuit of richSize `s` on the support-`w` full-width fragment.
THE HONEST RE-PRICING (the direction check): the transport is NOT
parameter-matching — the S0 resistance is consumed at the RE-PRICED budget
`s * 2^w` terms (the flattening's cost), so the chain's load is the S0
receipt at `s·2^w`, never at `s`; no parameter-matching S0→S2 transport is
claimed. -/
theorem certInvAC0_of_certInvC (cert : List (List Bool)) (s w n : Nat)
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (hC : B5C.ResistsC cert (s * 2 ^ w)) : B5F.CertInvAC0 s w n cert :=
  ⟨hu, hsep, resistsRich_of_resistsC n cert s w hu hC⟩

/-- **THE S2→D4 CERTIFICATE CHAIN (PROVEN — Block5g's banked
`resistsD4_of_resistsRich` consumed at the certificate level):** the S2
certificate IS the D4 certificate at ANY inner budget `b` — the
mirror/containment (the depth-4 class's first extra layer is priced, not
class-widening, at the gate-count measure). -/
theorem certInvD4_of_certInvAC0 (cert : List (List Bool)) (s b w n : Nat)
    (h : B5F.CertInvAC0 s w n cert) : B5G.CertInvD4 s b w n cert :=
  ⟨h.1, h.2.1, B5G.resistsD4_of_resistsRich cert s b w n h.2.2⟩

/-- **THE COMPOSED STRATA CHAIN (PROVEN):** the S0 receipt's certificate
transports UP the strata — S0 (at the re-priced `s·2^w` budget) → S2 → D4
(at any inner budget `b`) — the two banked transports chained. -/
theorem certInvD4_of_certInvC (cert : List (List Bool)) (s b w n : Nat)
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (hC : B5C.ResistsC cert (s * 2 ^ w)) : B5G.CertInvD4 s b w n cert :=
  certInvD4_of_certInvAC0 cert s b w n (certInvAC0_of_certInvC cert s w n hu hsep hC)

/-- **THE COMPOSED STRATA CHAIN, BUDGETED FORM (PROVEN — Block5r's
`certInvD4B_of_resistsRich` consumed at the chain's S2 stage):** the same
upward chain into the BUDGETED D4 certificate (Block5m's `ResistsD4B`), at
every budget `b` — `resistsC → resistsRich → resistsD4B`. -/
theorem certInvD4B_of_certInvC (cert : List (List Bool)) (s b w n : Nat)
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (hC : B5C.ResistsC cert (s * 2 ^ w)) : B5R.CertInvD4B b s w n cert :=
  B5R.certInvD4B_of_resistsRich cert s b w n hu hsep
    (resistsRich_of_resistsC n cert s w hu hC)

/-! #### 3b. The chain at the window level (the rung-indexed forms) -/

/-- **THE S0→S2 WINDOW CHAIN (PROVEN):** a window at the re-priced S0 budget
`s·2^w` gives the S2 window at rung `s` with support `w` — the same window,
the same certificate. -/
theorem trackInvAC0_of_trackInvC (s w : Nat) (h : Closure.TrackInvC (s * 2 ^ w)) :
    B5F.TrackInvAC0 s := by
  obtain ⟨n, cert, hunif, hsep, hres⟩ := h
  exact ⟨w, n, cert, hunif, hsep, resistsRich_of_resistsC n cert s w hunif hres⟩

/-- **THE S2→D4 WINDOW CHAIN (PROVEN):** the S2 window IS the D4 window at
any inner budget `b`. -/
theorem trackInvD4_of_trackInvAC0 (b s : Nat) (h : B5F.TrackInvAC0 s) :
    B5G.TrackInvD4 s := by
  obtain ⟨w, n, cert, hunif, hsep, hres⟩ := h
  exact ⟨b, w, n, cert, hunif, hsep, B5G.resistsD4_of_resistsRich cert s b w n hres⟩

/-- **THE COMPOSED S0→D4 WINDOW CHAIN (PROVEN):** the S0 window at the
re-priced budget `s·2^w` transports UP through S2 to the D4 window. -/
theorem trackInvD4_of_trackInvC (b s w : Nat) (h : Closure.TrackInvC (s * 2 ^ w)) :
    B5G.TrackInvD4 s :=
  trackInvD4_of_trackInvAC0 b s (trackInvAC0_of_trackInvC s w h)

/-! #### 3c. The chain's missing link at the DAG stratum (named, not claimed) -/

/-- **THE MISSING LINK, NAMED (NOT CLAIMED):** no banked transport carries
the S2 resistance clause into the DAG class's resistance clause
(`B5Q2.ResistsDag`) at any budget — the DAG class's SHARING is not
functionally contained in the flat gate class at the same size budget (a
shared gate is ONE `dagSize` unit while its consumers' uses are free;
Block5h's `no_cons_decomp` priced exactly this measure divergence).
The link is named as the hypothesis-shaped obligation the final assembly
must supply if the DAG leg is to ride the S0/S2 receipts; whether it holds
is a DATA question, never claimed here. -/
def ResistsDag_of_ResistsRichObl (cert : List (List Bool)) (s w n : Nat) : Prop :=
  ResistsRich cert s w n → B5Q2.ResistsDag cert s w n

/-- **THE MISSING LINK'S COMPOSED FORM, NAMED (NOT CLAIMED):** the S0
receipt would transport to the DAG resistance only THROUGH the missing
S2→DAG link — the composed obligation, named for the assembly's fill-in
ledger. -/
def ResistsDag_of_ResistsCObl (cert : List (List Bool)) (s w n : Nat) : Prop :=
  B5C.ResistsC cert (s * 2 ^ w) → B5Q2.ResistsDag cert s w n

/-- **WHAT DOES CHAIN INTO THE DAG AT RUNG 1 (PROVEN — the honest partial
link):** at rung 1 the DAG class's resistance DOES ride the S2 clause, with
the ON-point load made explicit: given a 1-gate rich resistance clause on
`cert` and an ON point of `cert`, every 1-gate DAG circuit errs on `cert`.
THE MECHANISM (Block5q2's own leaf-form proof pattern, generalized off A5):
a 1-gate DAG's gate is a LEAF (a `ref` at index 0 would dangle — the banked
`hwf` excludes it by form); with outs empty the circuit is the
constant-FALSE top, which the ON point errs on; with outs nonempty every
out index is 0 and the circuit's eval is the leaf's `midEvalR` — the S2
clause's err point transports verbatim. -/
theorem resistsDag_one_of_resistsRich (cert : List (List Bool)) (w n : Nat)
    (a : List Bool) (ha : a ∈ cert) (haT : satOfBits a = true)
    (h : ResistsRich cert 1 w n) : B5Q2.ResistsDag cert 1 w n := by
  intro c hsize hsup hwidth
  cases c with
  | mk gs outs hb hw =>
    obtain ⟨G, hgs⟩ : ∃ G, gs = [G] := by
      cases gs with
      | nil =>
        exfalso
        have h0 : ([] : List B5H.DagGate).length = 1 := hsize
        simp at h0
      | cons g gs' =>
        cases gs' with
        | nil => exact ⟨g, rfl⟩
        | cons x xs =>
          exfalso
          have h0 : (g :: x :: xs).length = 1 := hsize
          have h1 : (g :: x :: xs).length = xs.length + 1 + 1 := rfl
          omega
    subst hgs
    obtain ⟨g, hG⟩ : ∃ g : MidRich, G = B5H.DagGate.leaf g := by
      cases G with
      | leaf g => exact ⟨g, rfl⟩
      | ref j =>
        exfalso
        have h0 := hw 0 (by simp) j rfl
        omega
    subst hG
    -- every out index is 0 (bounds), and EVERY point's out-value is the
    -- leaf's midEvalR regardless of the resolution lookup
    have houts0 : ∀ (b : List Bool), ∀ k ∈ outs,
        B5H.dagValOf b [B5H.DagGate.leaf g] k = midEvalR g b := by
      intro b k hk
      have hk0 : k = 0 := by
        have hlt := hb k hk
        simp at hlt
        omega
      rw [hk0]
      rfl
    cases outs with
    | nil =>
      -- the constant-FALSE top: the ON point errs
      refine ⟨a, ha, ?_⟩
      rw [B5Q2.evalDag_false_of_outs_nil (B5H.Ac0Dag.mk [B5H.DagGate.leaf g] [] hb hw) a
        rfl, haT]
      exact fun h2 => Bool.noConfusion h2
    | cons j os =>
      -- the single leaf's eval = midEvalR: the S2 err point transports
      obtain ⟨a', ha', hne⟩ := h (Ac0Rich.mk [g]) rfl
        (fun g' hg' => by
          have hg1 : g' ∈ [g] := hg'
          rw [List.mem_singleton] at hg1
          subst hg1
          exact hsup (B5H.DagGate.leaf g') (by simp))
        (fun g' hg' i hi => by
          have hg1 : g' ∈ [g] := hg'
          rw [List.mem_singleton] at hg1
          subst hg1
          exact hwidth (B5H.DagGate.leaf g') (by simp) i hi)
      refine ⟨a', ha', ?_⟩
      have hany : B5H.evalDag (B5H.Ac0Dag.mk [B5H.DagGate.leaf g] (j :: os) hb hw) a'
          = midEvalR g a' := by
        show (j :: os).any (fun k => B5H.dagValOf a' [B5H.DagGate.leaf g] k)
            = midEvalR g a'
        exact B5Q2.any_const_of_all _ (j :: os) (by simp) (houts0 a')
      have hER : evalRich (Ac0Rich.mk [g]) a' = midEvalR g a' := by
        rw [evalRich_mk, B5G.any_singleton]
      rw [hany, ← hER]
      exact hne

/-- **THE RUNG-1 LINK AT THE CERTIFICATE LEVEL (PROVEN):** the S2
certificate at rung 1 with an ON point carries the DAG certificate at
rung 1 — the honest partial chain into the DAG stratum (the missing link's
rung-1 corner, with the ON-point load explicit; no general link claimed). -/
theorem certInvDag_one_of_certInvAC0 (cert : List (List Bool)) (w n : Nat)
    (a : List Bool) (ha : a ∈ cert) (haT : satOfBits a = true)
    (h : B5F.CertInvAC0 1 w n cert) : B5Q2.CertInvDag 1 w n cert :=
  ⟨h.1, h.2.1, resistsDag_one_of_resistsRich cert w n a ha haT h.2.2⟩

/-! ### 4. THE HONESTY LEDGER (what assembled, what chains, what fills) -/

/-!
**WHAT ASSEMBLED (all PROVEN, zero sorries in this file; every piece is a
consumption of a banked block's form):**

- THE STRATA INVENTORY (the four conditional closures re-banked as the
  assembly's legs: `trackInvC_all_leg` / `trackInvC_all_batch_leg` /
  `trackInvAC0_all_leg` / `trackInvD4_all_leg` / `trackInvDag_all_leg`);
- THE UNIFIED ∀-FORM (`TrackInvComposed` with the definitional pin
  `trackInvComposed_eq_conj`, the assembly `trackInvComposed_assembles`,
  the four legs `trackInvComposed_leg0` / `leg2` / `leg4` / `legDag`, the
  headline `trackInvComposed_all` (the four selection hypotheses carried
  UNDISCHARGED), and the from-one variant `trackInvComposed_all_from_one`);
- THE SCHEMA FORM (`DemonstratedWindows` — the τ-ledger [14, 12, 10] — with
  `schema_receipts` the demonstrated form and `schema_not_uniform` pinning
  that the ledger is PROPER, never the uniform claim);
- THE STRATA CHAIN (the certificate-level chains
  `certInvAC0_of_certInvC` / `certInvD4_of_certInvAC0` /
  `certInvD4_of_certInvC` / `certInvD4B_of_certInvC`; the window-level
  chains `trackInvAC0_of_trackInvC` / `trackInvD4_of_trackInvAC0` /
  `trackInvD4_of_trackInvC`; the rung-1 partial link into the DAG stratum
  `resistsDag_one_of_resistsRich` / `certInvDag_one_of_certInvAC0`).

**THE STRATA CHAIN'S VERDICT:**
- WHAT CHAINS: S0 → S2 → D4 (and → D4B), UPWARD, at the honest re-priced
  form — the S0 resistance consumed at `s·2^w` terms (BridgeAc0R's
  flattening cost), then the mirror/containment into D4 at any inner
  budget; and the rung-1 corner into the DAG stratum with the ON-point
  load explicit.
- WHAT DOES NOT CHAIN (named, never claimed): the GENERAL S2→DAG (hence
  S0→DAG) resistance transport — `ResistsDag_of_ResistsRichObl` /
  `ResistsDag_of_ResistsCObl`, the sharing's measure divergence; no
  parameter-matching S0→S2 transport (the re-pricing is the transport's
  honest form); no resistance claim of any kind is made here.

**THE ASSEMBLY'S REMAINING FILLS (the frontier's pieces, one-for-one):**
- the four selection hypotheses' discharges (`B5D.SelC`, `B5F.SelAC0`,
  `B5G.SelD4`, `B5Q2.SelDag`) — each a carried open item in its own block;
  when they land, `trackInvComposed_all`'s hypotheses discharge
  one-for-one and the unified ∀-form closes unconditionally;
- the DAG chain link's data question (`ResistsDag_of_ResistsRichObl`),
  priced by Block5q2's kernel-checked falsifier `dichotomy_half_dies`
  (the sharing's load is non-vacuous);
- the schema's uniform claim — NOT STATED anywhere; the demonstrated
  ledger only.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
definition above is a FILTER on the receipts, the rows and the banked
ledger, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

end B5S
