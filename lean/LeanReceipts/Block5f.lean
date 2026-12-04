import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5d
import Mathlib.Tactic

/-!
# B5F / BR3-d — THE DEPTH-3 INVARIANT SIDE: the condition-F analogue at S2

The BR3-d session (per `record/data/bridge_br3cd_pricing_paper_form.md` §2(c)),
run AFTER the census gate OPENED: `record/data/s2_sweep_results.json` banked the
DEPTH-3 rows (the S2SWEEP instrument, 6 runs at n = 6/8, s = 1..3, ALL WITNESS,
flatten-shadow check 0 mismatches at both windows — the instrument validated
against BridgeAc0R's own flattening). This file banks the S2 invariant-side's
step machinery, mirroring the S0 side's shape (Block5c's `defPairF` /
`certInvC_extend`, Block5d's `SelC` / conditional closure) over the RICH encoding
(BridgeAc0R's `MidRich` / `Ac0Rich` / `evalRich` / `richSize`).

THE GADGET = THE MIDDLE GATE. Block5c's condition F is the pair (t, rest) where
the new TERM t label-covers `errsSet rest cert`; the depth-3 analogue
`defPairF3` replaces the term by a rich middle gate `g` of support `|g.wires|`,
and `coversE3 g rest cert := ∀ a ∈ errsSetAC0 rest cert, midEvalR g a =
satOfBits a`. A gate's cover of a point IS the gate firing on it, so a gate's
cover of a set is a UNION-OF-SUBCUBES (the gate's true rows, flattened), NOT a
subcube — the richer cover shape Item 1 of the rung paper-form named.

THE THREE DATA CONSTRAINTS (§2(c)'s list), each respected:

(i) THE DEPTH-CONDITIONAL D1' FORM (never flat). The placement condition is
parameterized by the tower depth k (`HeadLockedAtS2 (2 * k) n g`), per the
k-sweep: at n = 8, s = 2 and s = 3, D1' is FALSIFIED AT EVERY SAMPLED k
(k = 1: 26 gate-placements read wires ≥ 2; k = 2: 11 read wires ≥ 4; k = 3:
2 read wires ≥ 6). No flat placement claim is stated anywhere.

(ii) THE PINFRONTIER — THE ESCAPE REALIZED AT DEPTH 3. The n = 8 ON set's
tower re-appears: tip `10101000`, k_deep = 3, two_k_deep = 6;
`P_gate_deepest_wire_read = 7 > 6`, with `gates_reading_past_tip = 1`: a cover
gate READS WIRE 7, ONE PAST THE TOWER TIP'S DEPTH 6 (the step-9 cover gate over
wires `[1, 7]`, truth table `0010`). The placement condition dodges the
beyond-tip-reading gates EXPLICITLY: `HeadLockedAtS2 (2 * k) n g` forbids every
wire ≥ 2 * k, so the wire-7 gate at 2k = 6 is outside the hypothesis's scope by
form. The exhibit is banked kernel-checked (`escapeGate`, `escapeGate_maxWire`,
`escapeGate_reads_past_tip`). (At n = 6 the escape is NOT realized:
`gates_reading_past_tip = 0` at all three rungs, P = 2 = 2k_deep.)

(iii) THE PROXY STATUS — the discharge is census-gated, NOW OPEN per the rows.
Before the S2SWEEP no depth-3 row existed; now the rows exist and falsify the
placement datum at the sampled windows — but the rows sample LOOP-GENERATED
covers (a sample of the (F)-pairs, not all of them), so D2's proxy status is
UNCHANGED: the rows are the census's first tier, the discharge of the
selection obligation remains open. `SelAC0` is a named HYPOTHESIS exactly as
`B5D.SelC` is.

THE S2 INVARIANT. The banked `CertInvAC0` (BridgeAc0) quantifies over
`Ac0Circ3` circuits with a measure parameter; the S2 invariant-side step must
live over `Ac0Rich` (the `MidRich` gates), so this file banks the rich-measure
mirror `B5F.CertInvAC0` — the three clauses verbatim (uniform length,
`MutuallySep`, the resistance clause `ResistsRich cert s w n`), with the
measure pinned to `richSize` and the support-w fragment the S2 window's
explicit parameter `w`. The step `certInvAC0_extend` mirrors
`B5C.certInvC_extend` verbatim; the packaging mirrors `B5D.SelC` /
`B5D.trackInvC_all_conditional` verbatim.

WHAT BANKS HERE (zero sorries):
1. the S2 transfer engine `evalRich_congr_head` (the midEval congruence: a gate
   reading only wires < h where a and p agree fires identically), mirroring
   Block5e's `dnfVal_congr_head`;
2. the S2 errs-set `errsSetAC0` (verbatim modulo `evalRich`), the defeats
   notions (`defeats3`, the ∀-form the biconditional and the step consume;
   `errsOn3`, the ∃-form verbatim as the pricing text writes it) and the
   constructive dichotomy `defeats3_or_witness3` pinning the two readings;
3. the condition-F biconditional's S2 form: forward `defPairF3_coversE3`
   (defeats → covers, unconditional), backward `coversE3_defeats_of_noOver`
   (conditional on the two glosses — no over-coverage on the FALSE points; no
   unrepairable OFF-err), and the combined exact iff `defPairF3_iff`;
4. the placement condition `HeadLockedAtS2` + the HYPOTHESIS-form helpers
   `TailHeadLockedS2` / `RestHeadLockedS2` / `PairHeadLockedS2` (never
   theorems — the datum is empirical, and the rows falsify it at the sampled
   windows), with the composition bridge and the misclassification transfer
   `misclassR_of_pairLock` and the data-matched wrapper `selAC0_dataMatched`;
5. the step `certInvAC0_extend` (closed, conditional on exactly the selection
   load `hF`, riding Block4's kernel-checked separation helpers verbatim);
6. the `SelAC0` packaging + the conditional closures
   `trackInvAC0_all_conditional` / `trackInvAC0_all_from_one_conditional`,
   from the banked bases `trackInvAC0_zero` / `trackInvAC0_one` (A5 at
   w = 1, n = 8, on BridgeAc0R's banked `a5_rich_resists`).

SCOPE: toy-invariant and receipt-filter work only — the rich encoding's
certificate algebra (`evalRich` / `midEvalR` / `satOfBits` over fixed-width
Bool lists). NOT a complexity claim. There is NO P = NP claim and NO P != NP
claim of any kind here or downstream. Every definition below is a FILTER on
the receipts and the rows, never a claim about SAT or circuits. A rung that
fails is a banked negative.
-/

set_option maxHeartbeats 100000000

namespace B5F

open Step

/-! ### 0. THE S2 TRANSFER ENGINE: the midEval congruence

Block5e's `dnfVal_congr_head` re-parameterized for `evalRich`: a rich gate
reads only its `wires`, MSB-first through `patIdx`, so agreement of two inputs
on the gate's wires makes the gate fire identically on both — and the circuit
congruence lifts it over the top OR under the head-lock (every gate reads only
wires < h). Note what is NOT needed: no tower alternation, no width condition
— the engine consumes only the wire-agreement. -/

/-- The pattern index is determined by the input's bits ON the support: two
inputs agreeing on every wire of `ws` have the same pattern index. -/
theorem patIdx_congr : ∀ (ws : List Nat) (a p : List Bool),
    (∀ i ∈ ws, a.getD i false = p.getD i false) → patIdx ws a = patIdx ws p := by
  intro ws
  induction ws with
  | nil => intro a p _; rfl
  | cons w ws' ih =>
    intro a p hag
    show (if a.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' a
        = (if p.getD w false then 1 else 0) * 2 ^ ws'.length + patIdx ws' p
    have h1 : a.getD w false = p.getD w false := hag w (by simp)
    rw [h1, ih a p (fun i hi => hag i (by rw [List.mem_cons]; exact Or.inr hi))]

/-- **THE MIDEVAL CONGRUENCE (the S2 engine's per-gate half, PROVEN):** a rich
middle gate fires identically on two inputs that agree on the gate's wires —
the truth-table row consulted is the same (`patIdx_congr`). -/
theorem midEvalR_congr (g : MidRich) (a p : List Bool)
    (hag : ∀ i ∈ g.wires, a.getD i false = p.getD i false) :
    midEvalR g a = midEvalR g p := by
  show g.tt.getD (patIdx g.wires a) false = g.tt.getD (patIdx g.wires p) false
  rw [patIdx_congr g.wires a p hag]

/-- The per-gate-list congruence under the head-lock. -/
theorem evalGates_congr (h : Nat) (a p : List Bool) : ∀ (gs : List MidRich),
    (∀ i : Nat, i < h → a.getD i false = p.getD i false) →
    (∀ g ∈ gs, ∀ i ∈ g.wires, i < h) →
    gs.any (fun g => midEvalR g a) = gs.any (fun g => midEvalR g p) := by
  intro gs
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs' ih =>
    intro hag hlock
    show (midEvalR g a || gs'.any (fun x => midEvalR x a))
        = (midEvalR g p || gs'.any (fun x => midEvalR x p))
    have hgm : midEvalR g a = midEvalR g p :=
      midEvalR_congr g a p (fun i hi => hag i (hlock g (by simp) i hi))
    rw [hgm, ih hag (fun gg hg i hi => hlock gg (by rw [List.mem_cons]; exact Or.inr hg) i hi)]

/-- **THE S2 TRANSFER ENGINE, PROVEN (mirroring Block5e's `dnfVal_congr_head`):**
a rich circuit whose every gate reads only wires `< h` evaluates identically
on two inputs agreeing on the first `h` bits — the midEval congruence lifted
over the top OR, gate by gate. The depth-conditional shape is exactly the
engine's: the head depth `h` is a free parameter (the certified head), never a
flat claim. -/
theorem evalRich_congr_head (h : Nat) (a p : List Bool) (c : Ac0Rich)
    (hagree : ∀ i : Nat, i < h → a.getD i false = p.getD i false)
    (hlock : ∀ g ∈ c.gates, ∀ i ∈ g.wires, i < h) :
    evalRich c a = evalRich c p := by
  revert hagree hlock
  cases c with
  | mk gs =>
    intro hagree hlock
    exact evalGates_congr h a p gs hagree hlock

/-! ### 1. THE PAIR CIRCUIT AND THE S2 DEFEATS NOTIONS

The pricing text's `g :::: rest` — the (s+1)-gate circuit the pair names: the
head gate prepended to the rest's gate list. An `Ac0Rich` circuit IS a flat
gate list (`richSize` = the list's length), so the decomposition mirrors the
DNF's `t :: rest` exactly. -/

/-- **THE PAIR CIRCUIT** (the spec's `g :::: rest`): one middle gate + the
rest's gates. -/
def pairCirc (g : MidRich) (rest : Ac0Rich) : Ac0Rich := Ac0Rich.mk (g :: rest.gates)

/-- The pair circuit's evaluation: the new gate's value OR the rest's —
`B5C.dnfVal_cons`'s S2 analogue, definitional. -/
theorem evalRich_pairCirc (g : MidRich) (rest : Ac0Rich) (a : List Bool) :
    evalRich (pairCirc g rest) a = (midEvalR g a || evalRich rest a) := rfl

/-- **THE S2 DEFEATS NOTION** (the S2 analogue of `B5C.defeats`, verbatim modulo
`evalRich`): a rich circuit DEFEATS the certificate when it classifies every
point of cert correctly — the pointwise negation of the resistance clause.
This is the form the biconditional (`defPairF3_coversE3` /
`coversE3_defeats_of_noOver`) and the step's dichotomy consume, exactly as
`B5C.defeats_cons_iff` / `B5C.resistsC_extend` consume `B5C.defeats`.

THE PRICING TEXT'S ∃-READING, BANKED SEPARATELY: the pricing text writes the
defeats notion as `∃ a ∈ cert, evalRich c a ≠ satOfBits a`; that form is the
ERRS-FORM (the certificate-side witness), banked verbatim as `errsOn3` below,
and `defeats3_or_witness3` pins the two readings together: a circuit either
defeats cert or cert witnesses an error on it — no third case. -/
def defeats3 (cert : List (List Bool)) (c : Ac0Rich) : Prop :=
  ∀ a ∈ cert, evalRich c a = satOfBits a

/-- **THE ERRS-FORM** (the pricing text's ∃-reading, verbatim): the circuit
errs on SOME certificate point — the resistance clause's witness shape, and
exactly the second disjunct of the dichotomy below. -/
def errsOn3 (cert : List (List Bool)) (c : Ac0Rich) : Prop :=
  ∃ a ∈ cert, evalRich c a ≠ satOfBits a

/-- **THE CONSTRUCTIVE DICHOTOMY (PROVEN, `B5C.defeats_or_witness`'s S2
analogue):** a rich circuit either defeats cert or cert witnesses an error on
it — the witness is found along cert's spine, no classical choice. -/
theorem defeats3_or_witness3 (cert : List (List Bool)) (c : Ac0Rich) :
    defeats3 cert c ∨ errsOn3 cert c := by
  unfold defeats3 errsOn3
  induction cert with
  | nil => exact Or.inl fun a ha => by simp at ha
  | cons c' cs ih =>
    by_cases hb : evalRich c c' = satOfBits c'
    · rcases ih with hcor | ⟨a, ha, hne⟩
      · refine Or.inl fun b hb2 => ?_
        rcases List.mem_cons.mp hb2 with rfl | hb2'
        · exact hb
        · exact hcor b hb2'
      · exact Or.inr ⟨a, by simp [ha], hne⟩
    · exact Or.inr ⟨c', by simp, hb⟩

/-! ### 2. THE S2 ERRS-SET — the paper-form §2's `E(rest)` at the rich measure -/

/-- **THE S2 ERRS-SET** `E(rest)` of the rich circuit `rest` on the certificate
`cert`: the points of cert where `rest`'s evaluation disagrees with the point's
label — the S2 analogue of `B5C.errsSet`, verbatim modulo `evalRich`. -/
def errsSetAC0 (c : Ac0Rich) (cert : List (List Bool)) : List (List Bool) :=
  cert.filter (fun a => evalRich c a != satOfBits a)

/-- Errs-set membership, forward: a cert point that rest errs on IS in
`E(rest)`. -/
theorem mem_errsSetAC0 {cert : List (List Bool)} {rest : Ac0Rich} {a : List Bool}
    (ha : a ∈ cert) (herr : evalRich rest a ≠ satOfBits a) :
    a ∈ errsSetAC0 rest cert := by
  refine List.mem_filter.mpr ⟨ha, ?_⟩
  show (evalRich rest a != satOfBits a) = true
  cases hb : evalRich rest a <;> cases hc : satOfBits a
  · rw [hb, hc] at herr; exact absurd rfl herr
  · rfl
  · rfl
  · rw [hb, hc] at herr; exact absurd rfl herr

/-- Errs-set membership, backward: a point of `E(rest)` is a cert point where
rest errs. -/
theorem errsSetAC0_mem {cert : List (List Bool)} {rest : Ac0Rich} {a : List Bool}
    (h : a ∈ errsSetAC0 rest cert) : a ∈ cert ∧ evalRich rest a ≠ satOfBits a := by
  have hmem := List.mem_filter.mp h
  refine ⟨hmem.1, fun he => ?_⟩
  have hpb : (evalRich rest a != satOfBits a) = true := hmem.2
  rw [he] at hpb
  cases hc : satOfBits a <;> rw [hc] at hpb <;> exact absurd hpb (by simp)

/-- **THE S2 ERRS-SET IS NEVER EMPTY ON A RESISTING CERTIFICATE (PROVEN,
`B5C.errsSet_nonempty`'s S2 analogue):** rung s's resistance clause restated
pointwise — every s-gate circuit on the support-w full-width fragment has a
nonempty errs-set on a resisting certificate. -/
theorem errsSetAC0_nonempty (cert : List (List Bool)) (s w n : Nat)
    (hres : ResistsRich cert s w n) (rest : Ac0Rich) (hsize : richSize rest = s)
    (hsup : richSupportW rest w) (hwidth : richWidth n rest) :
    errsSetAC0 rest cert ≠ [] := by
  intro hnil
  obtain ⟨a, ha, herr⟩ := hres rest hsize hsup hwidth
  have hmem : a ∈ errsSetAC0 rest cert := mem_errsSetAC0 ha herr
  rw [hnil] at hmem
  simp at hmem

/-! ### 3. CONDITION F AT S2: the gadget = the middle gate

THE SIZE BOOKKEEPING (the honest choice, stated): `defPairF3` pins
`richSize rest = s` EXACTLY — the banked resistance clause
(`ResistsRich cert s w n`) pins `richSize c = s` exactly, so the (s+1)-gate
circuit decomposes as ONE HEAD GATE + AN EXACTLY-s-GATE REST, mirroring the
DNF's `t :: rest` with `rest.length = s` verbatim. The pricing text's
"`rest.richSize ≤ s - 1`" form belongs to a measure-≤ variant the banked S2
schema does not carry (there is no `≤`-measure resistance clause banked at
S2), so no padding/padding-analogue case arises: `Ac0Rich` is a FLAT gate
list, and `rich_decomp` below is the exact decomposition. -/

/-- **THE S2 GATE COVER** (the union-of-subcubes cover): the head gate
label-covers the errs-set of `rest` on `cert` — at every point where `rest`
errs, the gate FIRES exactly to the point's label (a gate's cover of a point =
the gate fires on it, so `coversE3` is a union-of-subcubes cover, not a
subcube cover). -/
def coversE3 (g : MidRich) (rest : Ac0Rich) (cert : List (List Bool)) : Prop :=
  ∀ a ∈ errsSetAC0 rest cert, midEvalR g a = satOfBits a

/-- **defPairF3 — CONDITION F AT S2** on the pair `(g, rest)` against `cert`
at rung `s`: `rest` has exactly `s` gates, and the pair circuit `g :::: rest`
DEFEATS `cert`. This carries the pricing text's characterization "the pair
defeats the certificate iff the new gate g label-covers rest's errs-set
E(rest)" at the strength the biconditional below banks. -/
def defPairF3 (cert : List (List Bool)) (s : Nat) (g : MidRich) (rest : Ac0Rich) : Prop :=
  richSize rest = s ∧ defeats3 cert (pairCirc g rest)

/-- **THE BICONDITIONAL'S CONS-SHAPE (PROVEN, `B5C.defeats_cons_iff`'s S2
analogue):** the pair circuit defeats cert iff, at every point of cert, either
the new gate alone already carries the point's label (the ON side of the
label-cover), or the gate is refused there and `rest` was already correct (the
FALSE side: no over-coverage). -/
theorem defeats3_cons_iff (cert : List (List Bool)) (g : MidRich) (rest : Ac0Rich) :
    defeats3 cert (pairCirc g rest) ↔
      ∀ a ∈ cert, (midEvalR g a = true ∧ satOfBits a = true) ∨
                  (midEvalR g a = false ∧ evalRich rest a = satOfBits a) := by
  constructor
  · intro h a ha
    have hpt : (midEvalR g a || evalRich rest a) = satOfBits a := by
      have h0 := h a ha
      rwa [evalRich_pairCirc] at h0
    cases hs : satOfBits a
    · cases ht : midEvalR g a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · rw [ht, hs] at hpt
        simp at hpt
    · cases ht : midEvalR g a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · exact Or.inl ⟨rfl, rfl⟩
  · intro h a ha
    have hpt := h a ha
    rw [evalRich_pairCirc]
    rcases hpt with ⟨ht, hs⟩ | ⟨ht, hd⟩
    · rw [ht, hs]
      rfl
    · rw [ht]
      simp only [Bool.false_or]
      exact hd

/-- **CONDITION F AT S2, FORWARD DIRECTION (PROVEN):** a pair satisfying
`defPairF3` label-covers the errs-set — the pricing text's one-line (F) is a
consequence of the pair's defeating cert. -/
theorem defPairF3_coversE3 {cert : List (List Bool)} {s : Nat} {g : MidRich}
    {rest : Ac0Rich} (h : defPairF3 cert s g rest) : coversE3 g rest cert := by
  have hdef : defeats3 cert (pairCirc g rest) := h.2
  intro a ha
  obtain ⟨hac, herr⟩ := errsSetAC0_mem ha
  rcases (defeats3_cons_iff cert g rest).mp hdef a hac with ⟨ht, hs⟩ | ⟨ht, hd⟩
  · rw [ht, hs]
  · exact absurd hd herr

/-- **CONDITION F AT S2, CONVERSE DIRECTION (PROVEN, with the exact side
clauses — the S2 glosses' forms):** if the gate `g` label-covers `E(rest)`,
over-fires on no FALSE point of cert where `rest` was already correct, and
`E(rest)` carries no unrepairable OFF-err (a point where `rest` says TRUE over
a FALSE label cannot be repaired by ANY gate — the top OR keeps the rest's
TRUE), then the pair circuit defeats cert — i.e. the pair satisfies
`defPairF3`'s second component. With `defPairF3_coversE3` this banks both
directions of the pricing text's "defeats iff label-covers", with the two
glosses the one-line (F) glosses made explicit.

THE GLOSSES' STATUS (the honest ledger): both glosses are HYPOTHESES here —
they close the backward direction exactly as `B5C.coversE_defeats_of_noOver`'s
glosses close the S0 backward direction; what does NOT close (named, not
proven): (a) the DISCHARGE of the glosses for the census rows' actual gates —
the rows realize the ESCAPE (a repair gate reading wire 7 at 2k = 6), so a
placement-conditioned discharge must exclude the escape gates and then certify
the glosses on the survivors (the census's next tier; D2 stays a proxy — the
rows sample loop-generated covers, a sample of the (F)-pairs, not all of
them); (b) no claim that the union-of-subcubes cover shape reduces to a
subcube shape (the richer cover shape is carried by `coversE3` itself). -/
theorem coversE3_defeats_of_noOver {cert : List (List Bool)} {g : MidRich}
    {rest : Ac0Rich}
    (hcov : coversE3 g rest cert)
    (hno : ∀ a ∈ cert, satOfBits a = false → evalRich rest a = false →
      midEvalR g a = false)
    (hun : ∀ a ∈ errsSetAC0 rest cert, satOfBits a = true) :
    defeats3 cert (pairCirc g rest) := by
  intro a ha
  rw [evalRich_pairCirc]
  by_cases hmemE : a ∈ errsSetAC0 rest cert
  · have hlab : midEvalR g a = satOfBits a := hcov a hmemE
    have hT : satOfBits a = true := hun a hmemE
    rw [hlab, hT]
    rfl
  · have hcorr : evalRich rest a = satOfBits a := by
      by_cases heq : evalRich rest a = satOfBits a
      · exact heq
      · exact absurd (mem_errsSetAC0 ha heq) hmemE
    rw [hcorr]
    cases hl : satOfBits a
    · have h0 : midEvalR g a = false := hno a ha hl (hcorr.trans hl)
      rw [h0]
      rfl
    · cases ht : midEvalR g a <;> rfl

/-- **THE EXACT COMBINED BICONDITIONAL (PROVEN):** `defPairF3 cert s g rest`
holds iff the size bookkeeping holds, the gate label-covers `E(rest)`, AND the
two glosses hold — the full two-sided form, with the glosses as explicit
conjuncts. The forward direction derives the glosses FROM the pair's defeat
(noOver from the FALSE side of `defeats3_cons_iff`; hun because an unrepairable
OFF-err kills the pair's correctness outright), so the S2 form closes exactly
as far as the S0 form closes — no more, no less. -/
theorem defPairF3_iff (cert : List (List Bool)) (s : Nat) (g : MidRich)
    (rest : Ac0Rich) :
    defPairF3 cert s g rest ↔
      richSize rest = s ∧ coversE3 g rest cert ∧
      (∀ a ∈ cert, satOfBits a = false → evalRich rest a = false →
        midEvalR g a = false) ∧
      (∀ a ∈ errsSetAC0 rest cert, satOfBits a = true) := by
  constructor
  · intro h
    refine ⟨h.1, defPairF3_coversE3 h, ?_, ?_⟩
    · -- noOver, from the pair's defeat: the FALSE side refuses the gate
      intro a ha hF hrest
      rcases (defeats3_cons_iff cert g rest).mp h.2 a ha with ⟨ht, hs⟩ | ⟨ht, hd⟩
      · exact Bool.noConfusion (hs.symm.trans hF)
      · exact ht
    · -- hun, from the pair's defeat: an unrepairable OFF-err is impossible
      intro a ha
      obtain ⟨hac, herr⟩ := errsSetAC0_mem ha
      rcases (defeats3_cons_iff cert g rest).mp h.2 a hac with ⟨ht, hs⟩ | ⟨ht, hd⟩
      · exact hs
      · exact absurd hd herr
  · rintro ⟨hsize, hcov, hno, hun⟩
    exact ⟨hsize, coversE3_defeats_of_noOver hcov hno hun⟩

/-! ### 4. THE PLACEMENT CONDITION (the honest S2 D1'-analogue, per the rows)

THE DEPTH-CONDITIONAL FORM (never flat): every placement predicate is
parameterized by the tower depth `k` (the head length `2 * k`), per the
k-sweep in the rows.

THE ROWS' DATUM (record/data/s2_sweep_results.json, the n = 8 WITNESS rungs):
at n = 8, s = 2 and s = 3, the placement verdicts are FALSIFIED AT EVERY
SAMPLED k — k = 1: 26 gate-placements read wires ≥ 2; k = 2: 11 read wires
≥ 4; k = 3: 2 read wires ≥ 6, and ONE gate reads wire 7, PAST the tip's depth
6 (`gates_reading_past_tip = 1`, `P_gate_deepest_wire_read = 7 > 6 =
two_k_deep`) — THE ESCAPE REALIZED AT DEPTH 3. The helpers below are
HYPOTHESES (never theorems — the datum is empirical, and the rows falsify the
absolute form); each doc carries the falsification. The dodge is IN THE FORM:
`HeadLockedAtS2 (2 * k) n g` forbids every wire ≥ 2 * k, so the wire-7 gate at
2k = 6 is outside the hypothesis's scope by construction — the escape gates
are excluded explicitly, and the falsification prices that exclusion (the
(F)-pairs with escape-reading repair gates fall outside the hypothesis's
reach). -/

set_option linter.unusedVariables false in
/-- **THE S2 HEAD-LOCK (the placement condition's gate predicate).** A rich
middle gate is head-locked at depth `h` when it reads only wires `< h` — the
head-lock's S2 form. The input width `n` is carried for signature parity with
the S0 predicate `B5E.HeadLockedAt n h u`; the gate predicate needs only `h`
(the full-width fragment is the separate predicate `richWidth n`). -/
def HeadLockedAtS2 (h n : Nat) (g : MidRich) : Prop := ∀ w ∈ g.wires, w < h

/-- **THE DEEPEST WIRE A GATE READS** (FILTERS, computable): the S2 analogue
of `B5E.pinDepthOf` — the DNF P pins LITERALS, the rich P_gate READS WIRE
supports (the rows' own side-by-side reading note in `tower_vs_dnf`). -/
def gateMaxWire (g : MidRich) : Nat := g.wires.foldr Nat.max 0

/-- **STRUCTURAL HELPER D2' AT S2 — THE REPAIRING GATE'S HEAD-LOCK
(HYPOTHESIS-FORM, NOT A THEOREM — the datum is empirical).** For every
(F)-pair, the repairing gate `g` is head-locked at the tower tip's depth
`2 * k`.

THE ROWS' FALSIFICATION (the census gate is OPEN, and this is what it says):
FALSIFIED at every sampled k at the n = 8 WITNESS rungs (s = 2, 3) — at the
tip's own depth k = 3 (2k = 6) TWO gate-placements read wires ≥ 6, and ONE
reads wire 7 > 6 (the step-9 gate over wires `[1, 7]`, truth table `0010`,
banked kernel-checked as `escapeGate` below). At n = 6 (s = 1, 2, 3) the
escape is NOT realized (`gates_reading_past_tip = 0`), but D1' is still
falsified at the sampled k (gate-placements reading wires ≥ 2k exist: 1, 4, 4
falsifiers). The hypothesis's FORM already dodges the beyond-tip readers
(`HeadLockedAtS2 (2 * k)` forbids wires ≥ 2 * k); the falsification says the
dodge is a real cost — the escape-reading repair gates fall outside this
hypothesis's reach, exactly the pricing's "the placement condition must dodge
the beyond-tip-reading gates explicitly". -/
def TailHeadLockedS2 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
    defPairF3 cert s g rest → HeadLockedAtS2 (2 * k) n g

set_option linter.unusedVariables false in
/-- **STRUCTURAL HELPER D1' AT S2 — THE TAIL GATES' HEAD-LOCK (HYPOTHESIS-FORM,
NOT A THEOREM).** Every gate of every s-gate rest is head-locked at the tip's
depth `2 * k` — the S2 analogue of `B5E.TailHeadLockedH` (the DNF tails'
head-lock), over the rich gates. THE ROWS' FALSIFICATION: at n = 8 s = 2, 3
the cover circuits' gates read past 2k at every sampled k (the cover events
are the tails the next step's gate repairs), and at n = 6 the same at
2k = 2 — the D1' analogue is falsified at every sampled window, never flat.
(`cert` is carried for signature parity with the other placement helpers; the
tail lock quantifies over ALL s-gate rests, unconditionally.) -/
def RestHeadLockedS2 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (rest : Ac0Rich), richSize rest = s →
    ∀ rg ∈ rest.gates, HeadLockedAtS2 (2 * k) n rg

/-- **THE PAIR HEAD-LOCK (HYPOTHESIS-FORM):** every gate of every (F)-pair —
the repairing gate AND the tail's gates — is head-locked at the tip's depth
`2 * k`. This is the form the misclassification transfer consumes: the pair's
firing on the ON tip must transfer to the entering point, which needs EVERY
gate of the pair locked (whichever gate fires on the tip must fire on the
point). -/
def PairHeadLockedS2 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
    defPairF3 cert s g rest →
    ∀ gg ∈ g :: rest.gates, HeadLockedAtS2 (2 * k) n gg

/-- **THE COMPOSITION BRIDGE (PROVEN, `B5E.headLocked_of_covering`'s S2
analogue):** the two hypothesis-forms compose into the pair head-lock —
the repairing gate's lock (D2') plus the tail gates' lock (D1') give every
gate of every (F)-pair the lock. -/
theorem pairHeadLockedS2_of_parts (cert : List (List Bool)) (s n k : Nat)
    (hrest : RestHeadLockedS2 cert s n k) (hrep : TailHeadLockedS2 cert s n k) :
    PairHeadLockedS2 cert s n k := by
  intro g rest hsize hF gg hgg
  rcases List.mem_cons.mp hgg with rfl | hgg'
  · exact hrep _ rest hsize hF
  · exact hrest rest hsize gg hgg'

/-! #### THE ESCAPE GATE, AS BANKED DATA (kernel-checked)

The n = 8, s = 2 run's step-9 cover gate: wires `[1, 7]`, truth table `0010` —
the gate that READS WIRE 7, ONE PAST the tower tip's depth 6 (`two_k_deep =
6`, tip `10101000`). This is the escape the placement condition must dodge,
banked here as an exhibit the kernel checks. -/

/-- The escape gate (the rows' step-9 cover gate, verbatim). -/
def escapeGate : MidRich :=
  MidRich.mk [1, 7] [false, false, true, false] (by norm_num) (by simp)

/-- The escape gate's deepest wire IS 7 — `P_gate_deepest_wire_read = 7` at the
n = 8 WITNESS rungs. -/
theorem escapeGate_maxWire : gateMaxWire escapeGate = 7 := by
  unfold gateMaxWire escapeGate
  rfl

/-- **THE ESCAPE, REALIZED (PROVEN):** the escape gate is NOT head-locked at
the tip's depth 6 — it reads wire 7 ≥ 6, the beyond-tip reading the placement
condition must exclude. The exclusion is `HeadLockedAtS2`'s own form. -/
theorem escapeGate_reads_past_tip : ¬ HeadLockedAtS2 6 8 escapeGate := by
  intro hall
  have h7 : 7 < 6 := hall 7 (by simp [escapeGate])
  omega

/-! ### 5. THE MISCLASSIFICATION TRANSFER AT S2 (the conditional hard half) -/

/-- **THE S2 MISCLASSIFICATION, CONDITIONALLY CLOSED (PROVEN,
`B5E.misclass_of_headH`'s S2 analogue):** for an (F)-pair `(g, rest)` — which
by `defPairF3`'s second clause DEFEATS cert, hence says TRUE on the ON tip
a ∈ cert — whose every gate is head-locked at the certified head h, the S2
transfer engine (`evalRich_congr_head`) forces the pair to say TRUE on every
point p agreeing with the tip on the first h bits; since the entering point is
OFF, the pair errs on p: exactly the selection's misclassification clause.
No length hypotheses: the rich reading consumes `getD`, so the agreement form
is the getD form. -/
theorem misclassR_of_pairLock (cert : List (List Bool)) (s : Nat) (p a : List Bool)
    (g : MidRich) (rest : Ac0Rich) (h : Nat)
    (hA : a ∈ cert) (haT : satOfBits a = true) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < h → p.getD i false = a.getD i false)
    (hlock : ∀ gg ∈ (pairCirc g rest).gates, ∀ i ∈ gg.wires, i < h)
    (hF : defPairF3 cert s g rest) :
    evalRich (pairCirc g rest) p ≠ satOfBits p := by
  have hfire : evalRich (pairCirc g rest) a = satOfBits a := hF.2 a hA
  rw [haT] at hfire
  have hpT : evalRich (pairCirc g rest) p = true :=
    ((evalRich_congr_head h a p (pairCirc g rest)
      (fun i hi => (hagree i hi).symm) hlock).symm.trans hfire)
  rw [hoff, hpT]
  exact fun h2 => Bool.noConfusion h2

/-- **THE EXACT DECOMPOSITION (PROVEN):** an (s+1)-gate rich circuit IS one
head gate + an exactly-s-gate rest — `Ac0Rich` is a flat gate list, so the
decomposition mirrors the DNF's `t :: rest` exactly, and no sub-size /
padding case arises (the banked clause pins `richSize c = s` exactly). -/
theorem rich_decomp (c : Ac0Rich) (s : Nat) (hsize : richSize c = s + 1) :
    ∃ (g : MidRich) (rest : Ac0Rich),
      c = Ac0Rich.mk (g :: rest.gates) ∧ richSize rest = s := by
  revert hsize
  cases c with
  | mk gs =>
    intro hsize
    cases gs with
    | nil =>
      exfalso
      simp only [richSize_mk, List.length_nil] at hsize
      omega
    | cons g gs' =>
      refine ⟨g, Ac0Rich.mk gs', rfl, ?_⟩
      simp only [richSize_mk, List.length_cons] at hsize
      simp only [richSize_mk]
      omega

/-! ### 6. THE S2 INVARIANT AND THE STEP (the `certInvC_extend` analogue) -/

/-- **THE S2 CORRECTED INVARIANT, RICH MEASURE** (the three clauses verbatim,
mirroring `B5C.CertInvC` / BridgeAc0's `CertInvAC0` — which quantifies over
`Ac0Circ3` and cannot carry the `MidRich` gates): uniform length, `MutuallySep`,
and the resistance clause at the rich measure over the support-w full-width
fragment (`ResistsRich cert s w n`, BridgeAc0R's banked S2 clause). The measure
is pinned to `richSize`; the fragment's support bound `w` is the S2 window's
explicit parameter (the banked window prices `s · 2^w ≤` the fan-in). -/
def CertInvAC0 (s w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsRich cert s w n

/-- **THE S2 WINDOW FORM** (mirroring BridgeAc0's `TrackInvAC0` at the rich
measure; the fragment's `w` is an existential component the base fixes):
there is a width, a support bound, and a certificate carrying the S2 invariant
at rung s. -/
def TrackInvAC0 (s : Nat) : Prop :=
  ∃ (w : Nat) (n : Nat) (cert : List (List Bool)), CertInvAC0 s w n cert

/-- **THE ONE-POINT STEP, CLOSED GIVEN THE SELECTION (PROVEN —
`B5C.certInvC_extend`'s S2 analogue, verbatim in shape):** the extended
certificate `cert ++ [p]` carries the S2 invariant at rung s + 1.
- (Uniformity) from cert's clause plus `hplen` — verbatim.
- (Separation, C1) FREE: `Step.offSeparated_of_ne` derives p's OFF-separation
  from mere `p ∉ cert`, and `Step.sep_extend_last` lifts it across the append —
  the kernel-checked Block4 wiring, reused verbatim.
- (Resistance, C2-side) the dichotomy `defeats3_or_witness3`: writing the
  (s+1)-gate circuit as one head gate + an exactly-s rest (`rich_decomp`),
  either it errs on cert (the old certificate witnesses the error) or it
  DEFEATS cert — i.e. `(g, rest)` is an (F)-pair, and the hypothesis `hF` (the
  selection's load) makes p the witness. THE HONEST PIN (as at
  `B5C.resistsC_extend`): the support/width side conditions the resistance
  clause quantifies are carried by the quantified circuit and are NOT consumed
  by the transfer — `hF` ranges over ALL (F)-pairs, unconditional on the
  fragment; the head-lock datum enters through the data-matched wrapper, which
  produces exactly this `hF` for the head-locked data. -/
theorem certInvAC0_extend (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : CertInvAC0 s w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hF : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p) :
    CertInvAC0 (s + 1) w n (cert ++ [p]) := by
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
  · unfold ResistsRich
    intro c hsize _hsupp _hwidth
    obtain ⟨g, rest, hceq, hrestsize⟩ := rich_decomp c s hsize
    subst hceq
    rcases defeats3_or_witness3 cert (Ac0Rich.mk (g :: rest.gates)) with hcor | ⟨a, ha, hne⟩
    · refine ⟨p, by simp, ?_⟩
      exact hF g rest hrestsize ⟨hrestsize, hcor⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

set_option linter.unusedVariables false in
/-- **THE DATA-MATCHED WRAPPER, ARBITRARY-HEAD FORM (PROVEN):** the S2
selection obligation's condition, exactly in the data-matched shape: the pair
head-lock at the certified head h (the hypothesis-form), the head-agreement at
h, and the OFF/freshness/uniformity halves read from the entering-point data.
The conclusion is EXACTLY the `hF` clause `certInvAC0_extend` consumes.
(`hcert` is carried for shape parity with the S0 wrapper
`B5E.selC_dataMatched_gen`; the S2 transfer consumes no length hypotheses —
the rich reading is getD-based.) -/
theorem selAC0_dataMatched_gen (cert : List (List Bool)) (s w n h : Nat)
    (p a : List Bool)
    (hcert : CertInvAC0 s w n cert)
    (hlock : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest →
      ∀ gg ∈ (pairCirc g rest).gates, ∀ i ∈ gg.wires, i < h)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < h → p.getD i false = a.getD i false) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p := by
  refine ⟨hfresh, hplen, fun g rest hsize hF => ?_⟩
  refine misclassR_of_pairLock cert s p a g rest h ha haT hoff hagree ?_ hF
  intro gg hgg i hi
  exact hlock g rest hsize hF gg hgg i hi

/-- **THE DATA-MATCHED WRAPPER, k-FORM (PROVEN):** the reformulated target at
the data's own parameterization — the certified head is the tower tip's depth
`2 * k`, the pair head-lock is the HYPOTHESIS-form `PairHeadLockedS2`, and the
per-entering-point head-agreement supplies the congruence at 2k. The rows
FALSIFY the pair head-lock at every sampled k at the n = 8 WITNESS rungs (with
the wire-7 escape realized at k = 3); the wrapper's form EXCLUDES the
escape-reading gates (they cannot satisfy `PairHeadLockedS2`), which is the
honest dodge the pricing demands — priced, not discharged. -/
theorem selAC0_dataMatched (cert : List (List Bool)) (s w n k : Nat) (p a : List Bool)
    (hcert : CertInvAC0 s w n cert)
    (hpair : PairHeadLockedS2 cert s n k)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < 2 * k → p.getD i false = a.getD i false) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p :=
  selAC0_dataMatched_gen cert s w n (2 * k) p a hcert
    (fun g rest hsize hF gg hgg i hi => hpair g rest hsize hF gg hgg i hi)
    ha haT hfresh hplen hoff hagree

/-! ### 7. THE SELAC0 PACKAGING AND THE CONDITIONAL CLOSURE

The `B5D.SelC` packaging verbatim, at the rich measure: the ∀-closure of the
S2 selection obligation, a named HYPOTHESIS never discharged by construction.
The discharge is census-gated (§2(c)'s constraint (iii)); the census gate is
OPEN (the S2SWEEP rows are banked) but the rows are the FIRST tier — the
loop-generated covers, a sample of the (F)-pairs — so the hypothesis stays a
hypothesis, with its falsification data carried in the helpers' docs. -/

/-- **THE S2 SELECTION HYPOTHESIS (the conditional closure's load):**
the ∀-closure of the step's remaining obligation, verbatim mirroring
`B5D.SelC` at the rich measure. For every rung `s`, every support bound `w`,
every width `n`, and every certificate `cert` carrying the S2 invariant,
exhibit the entering point p with
  (i)   `p ∉ cert` (feeds C1, which is free), and
  (ii)  `p.length = n` (the uniformity datum), and
  (iii) p misclassifies EVERY S2 (F)-pair: for every `(g, rest)` with
        `richSize rest = s` and `defPairF3 cert s g rest`, the point p errs on
        the pair circuit `g :::: rest`.
This is EXACTLY what the selection argument must provide at S2. -/
def SelAC0 : Prop :=
  ∀ (s w n : Nat) (cert : List (List Bool)), CertInvAC0 s w n cert →
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p

/-- The packaging pin: `SelAC0` is EXACTLY the ∀-closure of the selection
obligation over all `(cert, s, w, n)` instances — no more, no less
(`B5D.selC_iff_step_exists_all`'s S2 analogue). -/
theorem selAC0_iff_closure :
    SelAC0 ↔ ∀ (cert : List (List Bool)) (s w n : Nat), CertInvAC0 s w n cert →
      ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
        ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
          defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p := by
  constructor
  · intro hsel cert s w n hcert
    exact hsel s w n cert hcert
  · intro hall s w n cert hcert
    exact hall cert s w n hcert

/-- The one-instance elimination: `SelAC0` at the instance `(cert, s, w, n)`
IS the selection obligation for that instance — the one-line application the
selection argument's result plugs into. -/
theorem selAC0_elim (hsel : SelAC0) (s w n : Nat) (cert : List (List Bool))
    (hcert : CertInvAC0 s w n cert) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p :=
  hsel s w n cert hcert

/-! #### The banked bases (A5 at the rich measure) -/

/-- A5's points are mutually OFF-separated (from mere disequality, via
Block4's kernel-checked `offSeparated_of_ne` — every distinct pair of
Bool-lists differs at some index). -/
theorem mutuallySep_A5 : MutuallySep A5 := by
  intro a _ha b _hb hne
  exact Step.offSeparated_of_ne hne

/-- **RUNG ZERO of the S2 track (PROVEN):** A5 (w = 1, n = 8) carries the S2
invariant at rung 0 — the only richSize-0 circuit is the empty OR (constant
false), and A5's ON point `01000000` errs on it. -/
theorem trackInvAC0_zero : TrackInvAC0 0 := by
  refine ⟨1, 8, A5, a5_uniform, mutuallySep_A5, ?_⟩
  intro c hsize _hsup _hwidth
  cases c with
  | mk gs =>
    have hgs : gs = [] := by
      cases gs with
      | nil => rfl
      | cons x xs =>
        simp only [richSize_mk, List.length_cons] at hsize
        omega
    subst hgs
    refine ⟨false :: true :: List.replicate 6 false, a5_a_mem, ?_⟩
    show (false : Bool) ≠ satOfBits (false :: true :: List.replicate 6 false)
    rw [a5_head_on]
    exact fun h => Bool.noConfusion h

/-- **RUNG ONE of the S2 track (PROVEN, from the BANKED consumption):** A5
resists every rich circuit of richSize 1 on the support-1 full-width fragment
at width 8 (BridgeAc0R's banked `a5_rich_resists`, riding Rung2's banked
receipt at the banked form) — the S2 track's from-one base. -/
theorem trackInvAC0_one : TrackInvAC0 1 :=
  ⟨1, 8, A5, a5_uniform, mutuallySep_A5, a5_rich_resists⟩

/-! #### THE CONDITIONAL CLOSURES (PROVEN, zero sorries) -/

/-- **THE CONDITIONAL CLOSURE (PROVEN, `B5D.trackInvC_all_conditional`'s S2
analogue):** given the selection hypothesis `SelAC0`, the S2 invariant holds at
EVERY rung. By induction on s (the `Nat.rec` from the banked base
`trackInvAC0_zero`): the step takes the certificate from the induction
hypothesis, `SelAC0` at that instance produces the entering point p, and
`certInvAC0_extend` — fully proven above, conditional on exactly this
exhibition — concludes rung s + 1. One line per step.
The theorem's value is exactly that the selection argument instantiates
`hsel`; nothing here discharges it (the census gate is open; the rows are the
census's first tier; the discharge remains open). -/
theorem trackInvAC0_all_conditional (hsel : SelAC0) : ∀ s : Nat, TrackInvAC0 s := by
  intro s
  induction s with
  | zero => exact trackInvAC0_zero
  | succ s ih =>
    obtain ⟨w, n, cert, hcert⟩ := ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s w n cert hcert
    exact ⟨w, n, cert ++ [p], certInvAC0_extend cert s w n p hcert hp hplen hF⟩

/-- **THE FROM-ONE VARIANT (PROVEN):** the same closure with the induction
started at the banked base `trackInvAC0_one` (A5 at rung 1, from
BridgeAc0R's banked consumption) — the 0-case is not needed here. -/
theorem trackInvAC0_all_from_one_conditional (hsel : SelAC0) :
    ∀ s : Nat, 1 ≤ s → TrackInvAC0 s := by
  have step : ∀ s : Nat, TrackInvAC0 s → TrackInvAC0 (s + 1) := by
    intro s ih
    obtain ⟨w, n, cert, hcert⟩ := ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s w n cert hcert
    exact ⟨w, n, cert ++ [p], certInvAC0_extend cert s w n p hcert hp hplen hF⟩
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact trackInvAC0_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-! ### 8. THE HONESTY LEDGER (what closed, what is named, what the rows say) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the S2 transfer engine `evalRich_congr_head` (the midEval congruence, the
  per-gate halves `patIdx_congr` / `midEvalR_congr` / `evalGates_congr`);
- the S2 errs-set with both membership directions plus the nonemptiness on a
  resisting certificate (`errsSetAC0`, `mem_errsSetAC0`, `errsSetAC0_mem`,
  `errsSetAC0_nonempty`);
- the defeats notions and their constructive dichotomy (`defeats3`, `errsOn3`,
  `defeats3_or_witness3`);
- the condition-F biconditional's S2 form: forward unconditional
  (`defPairF3_coversE3`), backward conditional on the two glosses
  (`coversE3_defeats_of_noOver`), and the exact combined iff (`defPairF3_iff`)
  — the S2 form closes exactly as far as the S0 form closes;
- the placement condition's composition bridge
  (`pairHeadLockedS2_of_parts`) and the escape exhibit
  (`escapeGate_maxWire`, `escapeGate_reads_past_tip`);
- the misclassification transfer (`misclassR_of_pairLock`) and both
  data-matched wrappers (`selAC0_dataMatched_gen`, `selAC0_dataMatched`);
- the step `certInvAC0_extend` (closed, conditional on exactly the selection
  load `hF`; decomposition: ONE HEAD GATE + AN EXACTLY-s-GATE REST via
  `rich_decomp` — the old certificate witnesses the erring circuits, the
  selection hypothesis kills the defeating pairs; NO sub-size / padding case:
  `Ac0Rich` is a flat gate list and the banked clause pins the measure
  exactly);
- the packaging and both conditional closures (`SelAC0`,
  `selAC0_iff_closure`, `selAC0_elim`, `trackInvAC0_zero`, `trackInvAC0_one`,
  `trackInvAC0_all_conditional`, `trackInvAC0_all_from_one_conditional`).

**THE GLOSSES' STATUS:** both glosses (no over-coverage on the FALSE points;
no unrepairable OFF-err) are HYPOTHESES in the backward direction and are
DERIVED conjuncts in the forward direction (`defPairF3_iff`). What does NOT
close, named: (a) the glosses' discharge for the census rows' actual gates —
the rows realize the ESCAPE, so a placement-conditioned discharge must exclude
the escape gates (the hypothesis's form already does) and then certify the
glosses on the survivors; the rows sample loop-generated covers (a sample of
the (F)-pairs, not all), so D2's proxy status is unchanged; (b) no reduction
of the union-of-subcubes cover shape to a subcube shape (carried by
`coversE3` itself); (c) `SelAC0`'s discharge — the selection obligation at S2
is open, exactly as `B5D.SelC`'s is at S0; the rows' WITNESS verdicts (ν* > s
at every rung, all 6 runs) are the empirical guide, never a proof.

**THE ROWS' FALSIFICATIONS CARRIED:** at n = 8 s = 2, 3 the placement datum is
falsified at EVERY sampled k ∈ {1, 2, 3}, with the beyond-tip escape realized
at k = 3 (2 gate-placements read wires ≥ 6; one gate reads wire 7 > 6 —
`escapeGate`, kernel-checked). At n = 6 the escape is not realized
(`gates_reading_past_tip = 0`) but D1' is falsified at the sampled k. NO flat
placement claim is stated anywhere in this file; every placement predicate is
depth-conditional in k, hypothesis-form, with the falsification in its doc.

**The circle is unchanged. Toy-and-filter work only; every schema, measure,
predicate and datum above is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. NO P = NP claim and NO P != NP claim anywhere.**
-/

end B5F
