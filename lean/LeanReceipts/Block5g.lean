import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5d
import LeanReceipts.Block5f
import Mathlib.Tactic

/-!
# B5G / S3-D1 — THE DEPTH-4 INVARIANT SIDE: the class's step machinery, the mirror of Block5f one layer up

The S3-D1 session (per `record/data/bridge_s3_pricing_paper_form.md` §5-D1: "the
depth-4 class's step machinery (BR3-d's mirror at depth 4) ... mirroring Block5f
verbatim with the class widened one layer", priced 2-3 sessions, census-gated and
open-ended to discharge). The ladder discipline holds: NEVER SKIP A RUNG — this is
the cheapest honest rung between the banked depth-3 machinery (Block5f, BR3-d,
zero sorries) and the first genuinely circuit-shaped class (S3-D2's sharing).

## §A. THE DEPTH-4 ENCODING (the honest form, stated)

`D4Gate` = (a support `wires : List Nat` of DISTINCT wires `hnodup`, an inner
`Ac0Rich` circuit `inner`, the structural constraint `hinner`: every gate of
`inner` reads only positions `< wires.length` of the PROJECTED input, the
distinctness `hnodup`). The gate evaluates as `d4GateEval G a =
evalRich G.inner (projIn G.wires a)` — the inner depth-3 circuit computes the
gate's Boolean function ON THE SUPPORT: `projIn ws a = ws.map (fun w => a.getD w
false)` is the projection of the input onto the gate's wires (in the wires'
order), and `inner` reads the projected bits at positions `0 .. |wires| - 1`
(`hinner` is exactly that completeness constraint — the projection is stated
cleanly by `projIn` / `projIn_getD` / `hinner`, and the per-gate congruence
`d4GateEval_congr` DISCHARGES the inner layer's agreement through the banked S2
engine `evalRich_congr_head` applied to `inner` at head depth `|wires|`). The
projection `projIn ws a` is EXACTLY the truth-table row input: `projIn_eq_projRow`
proves `projIn ws a = projRow ws (patIdx ws a)` — the projected bits ARE the
`rowBit` expansion of the pattern index the flat truth-table form would consult.

`Ac0D4` = the top OR over `D4Gate`s — the same shape as `Ac0Rich`, one layer up:
the OR's disjuncts are no longer flat truth-table gates but SMALL S2 CIRCUITS
(the composition's first extra level).

## §B. THE MEASURE (the honest choice, stated)

- `d4Size c` = the GATE COUNT (the outer OR's fan-in), pinned EXACTLY — the
  mirror-faithful measure: it is what `d4_decomp` and the step's resistance
  clause consume, exactly as `richSize` is at S2.
- `d4InnerBudget c b` = the per-gate size cap: every gate's `richSize G.inner ≤
  b` — the composition's price knob, carried as a SEPARATE FRAGMENT predicate
  (exactly as `richSupportW` / `richWidth` are separate fragments at S2).
- `d4SupportW c w` = every gate's `|wires| ≤ w`; `d4Width n c` = every gate
  reads only wires `< n` — the two S2 fragments verbatim.

## §C. THE CLASS-CONTAINMENT DATUM (PROVEN here; the honest reading)

`d4GateEval_eq_midEvalR` proves: EVERY D4-gate evaluates identically, on ALL
inputs, to a flat truth-table gate — its MidRich MIRROR `mirrorGate G` over the
same support, with the truth table read off the inner's values on the `projRow`
row inputs (`ttOf`). Hence `evalD4_eq_evalRich_mirror` / `richSize_mirrorCirc` /
`resistsD4_of_resistsRich`: at the gate-count measure, the ENTIRE depth-4 class
is functionally contained in the S2 class at the same (s, w) — the containment
consumes NO inner budget (the budget fragment is invisible to the mirror).

THE HONEST READING (a FILTER datum, never a complexity claim): this is exactly
the pricing's §2(c) point — a MidRich gate is ALREADY an arbitrary Boolean
function of its support (the 2^w-row truth table), so the composition's first
extra layer, at the truth-table-gate pricing, is PRICED (the inner sizes,
`d4InnerBudget`), not class-widening. The genuinely new S3 content is the
SHARING (S3-D2's first gate-wire) and the composed-size measure that prices the
inner layer — both named downstream, neither claimed here. This is why the D4
base's resistance IS bankable without a new receipt: the S2 base transports
through the containment (`resistsD4_of_resistsRich` + BridgeAc0R's banked
`a5_rich_resists`), exactly the pricing's "no new receipt needed".

## §D. THE TWO-LAYER CONGRUENCE (the mirror's heart, PROVEN)

`evalD4_congr_head (h) (a p) (c) (hagree : ∀ i < h, a.getD i = p.getD i)
(hlock : ∀ G ∈ c.gates, ∀ i ∈ G.wires, i < h) : evalD4 c a = evalD4 c p` — the
S2 engine `evalRich_congr_head` composed through the projection: the outer
agreement → the per-gate projected agreement (`projIn_getD` + `atIdx_mem`) →
the inner evals agree (the banked engine at head depth `|wires|`, riding
`hinner`) → the OR agrees (the gate-list induction, `evalGatesD4_congr`).
Note what the depth-4 placement condition therefore needs: the lock on the
OUTER supports only — the inner layer needs NO lock (the projection makes the
inner agreement automatic). That weakening is the PLACEMENT-EVOLUTION DATUM
this instrument generates (§F below).

## §E. WHAT BANKS HERE (zero sorries)

1. the projection machinery (`projIn`, `projIn_getD`, `projIn_eq_projRow`,
   `projRow`, the per-gate congruence `d4GateEval_congr`) and the two-layer
   transfer engine `evalD4_congr_head` (per-gate half through the BANKED S2
   engine, OR half by the gate-list induction);
2. the D4 encoding (`D4Gate`, `Ac0D4`, `evalD4`), the measures (`d4Size` =
   gate count pinned exactly, `d4InnerBudget`, `d4SupportW`, `d4Width`), the
   pair circuit `pairD4` and the exact decomposition `d4_decomp` (one head
   D4-gate + an exactly-s-gate rest — `Ac0D4` is a flat gate list, mirroring
   `rich_decomp` mechanically);
3. the mirror/containment datum (`mirrorGate`, `d4GateEval_eq_midEvalR`,
   `evalD4_eq_evalRich_mirror`, `resistsD4_of_resistsRich`) — the D4 class's
   functional containment in S2 at the gate-count measure;
4. the D4 errs-set `errsSetD4` with both membership directions plus the
   nonemptiness on a resisting certificate, the defeats notions (`defeats4`,
   `errsOn4`) and the constructive dichotomy `defeats4_or_witness4`;
5. the condition-F biconditional's D4 form: forward `defPairF4_coversE4`
   (unconditional), backward `coversE4_defeats_of_noOver` (conditional on the
   two glosses — no over-coverage on the FALSE points; no unrepairable
   OFF-err), and the exact combined iff `defPairF4_iff` — closing exactly as
   far as the S2/S0 forms close, no more, no less; the glosses' discharge is
   NOT claimed (the census-gated status carried);
6. the placement condition `HeadLockedAtD4` + the HYPOTHESIS-form helpers
   `TailHeadLockedD4` / `RestHeadLockedD4` / `PairHeadLockedD4` (never
   theorems — the datum is empirical), the composition bridge
   `pairHeadLockedD4_of_parts`, the misclassification transfer
   `misclassD4_of_pairLock`, both data-matched wrappers
   (`selD4_dataMatched_gen` / `selD4_dataMatched`), and the escape exhibit
   RE-DERIVED at the new layer by exact lift (`escapeGateD4`: the depth-3
   escape gate lifts verbatim — same support, same function, same
   past-tip reading, `escapeGateD4_eval` / `escapeGateD4_reads_past_tip`);
7. the step `certInvD4_extend` (closed, conditional on exactly the selection
   load `hF4`, riding Block4's kernel-checked separation helpers verbatim);
8. the `SelD4` packaging + the pin + the elimination, the D4 bases
   (`trackInvD4_zero`: the empty-OR class errs on the ON point;
   `trackInvD4_one`: from the S2 base THROUGH the containment — the D4 base's
   resistance IS banked here, no new census needed), and both conditional
   closures (`trackInvD4_all_conditional` /
   `trackInvD4_all_from_one_conditional`).

## §F. THE PLACEMENT-EVOLUTION DATUM (what this instrument generates; the plan)

The placement conditions' evolution is the rung price Route C named. What
changes at depth 4, as banked forms:

- at depth 3 the lock is per-gate wire support (`HeadLockedAtS2 (2*k) n g`);
- at depth 4 the lock is per-gate OUTER support only (`HeadLockedAtD4 (2*k) n
  G`) — the inner layer is lock-free BY FORM (the projection + the engine make
  the inner agreement automatic). The D4 condition is therefore WEAKER in form
  than the S2 one, and the honest question the instrument generates is: does
  the weaker dodge still leave (F4)-pairs at all?
- THE FALSIFIER-FORWARD note (stated, never claimed): the depth-4 escape shape
  AWAITS THE DEPTH-4 CENSUS — the open empirical datum is whether a depth-4
  cover gate's outer support must read wires ≥ 2k at a sampled k where NO k
  survives the dodge (the placement hypothesis dying outright — a banked
  negative when found), together with the H-TRANS-at-depth-4 falsifier of the
  pricing's §2(a). The lifted exhibit `escapeGateD4` shows the dodge still
  excludes a REAL gate (it reads wire 7 > 6 = two_k_deep at the n = 8 tip's
  depth k = 3, and computes exactly the depth-3 escape gate's function), so the
  exclusion is not vacuous — but no depth-4 census row is claimed or generated
  here; the rows are the next session's sweep's deliverable.
- THE PLAN: at each sampled (n, s, k), census the depth-4 cover gates' outer
  supports (`d4GateMaxWire` is the computable instrument), compare each
  gate's deepest outer wire against 2k (the tip's depth), and record whether
  the escape is realized at depth 4 (`P_gate_deepest_wire_read > two_k_deep`)
  — the evolution rows the D1 instrument is built to generate, consumed by
  S3-D2 (the sharing) next.

SCOPE: toy-invariant and receipt-filter work only — the D4 encoding's
certificate algebra (`evalD4` / `d4GateEval` / `projIn` / `satOfBits` over
fixed-width Bool lists). NOT a complexity claim. There is NO P = NP claim and
NO P != NP claim of any kind here or downstream. Every definition below is a
FILTER on the receipts and the rows, never a claim about SAT or circuits. A
rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5G

open Step

/-! ### 0. THE LIST HELPERS (the projection machinery's base) -/

/-- The `any` of a singleton list, by the cons unfolding — the small helper
the escape exhibit's evaluation consumes. -/
theorem any_singleton {α : Type} (x : α) (f : α → Bool) : [x].any f = f x := by
  show (f x || ([] : List α).any f) = f x
  rw [show ([] : List α).any f = false from rfl, Bool.or_false]

/-- Pointwise-equal predicates give equal `any`s. -/
theorem any_congr {α : Type} (p q : α → Bool) : ∀ (l : List α),
    (∀ x ∈ l, p x = q x) → l.any p = l.any q := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    show (p x || xs.any p) = (q x || xs.any q)
    rw [h x (by simp), ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))]

/-- `any` commutes with `map`. -/
theorem any_map {α β : Type} (f : α → β) (q : β → Bool) : ∀ (l : List α),
    (l.map f).any q = l.any (fun x => q (f x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (q (f x) || (xs.map f).any q)
        = (q (f x) || xs.any (fun y => q (f y)))
    rw [ih]

/-- Pointwise-equal functions give equal `map`s. -/
theorem map_congr {α β : Type} (f g : α → β) : ∀ (l : List α),
    (∀ x ∈ l, f x = g x) → l.map f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    show f x :: xs.map f = g x :: xs.map g
    rw [h x (by simp), ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))]

/-- The `getD` reader agrees with BridgeAc0R's total `atIdx` reader in bounds. -/
theorem getD_atIdx : ∀ (l : List Bool) (i : Nat), i < l.length →
    l.getD i false = atIdx l i := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < xs.length := by
        simp only [List.length_cons] at hi
        omega
      show xs.getD i' false = atIdx xs i'
      exact ih i' hi'

/-- Two Bool lists of equal length with equal `getD` everywhere are equal. -/
theorem boolList_eq_of_getD : ∀ (l1 l2 : List Bool),
    l1.length = l2.length →
    (∀ i : Nat, i < l1.length → l1.getD i false = l2.getD i false) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 hlen _
    cases l2 with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    intro l2 hlen hget
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      have h0 : x = y := hget 0 (by simp)
      rw [h0, ih ys hlen' (fun i hi => by
        show xs.getD i false = ys.getD i false
        have h1 : i + 1 < (x :: xs).length := by simp only [List.length_cons]; omega
        exact hget (i + 1) h1)]

/-! ### 1. THE PROJECTION (the D4 gate's support reading, stated cleanly) -/

/-- **THE PROJECTION**: the input's bits ON the support `ws`, in the wires'
order — the |ws|-bit sub-input the D4 gate's inner circuit is fed. -/
def projIn (ws : List Nat) (a : List Bool) : List Bool :=
  ws.map (fun w => a.getD w false)

/-- The projection's length is the support's size. -/
theorem projIn_length (ws : List Nat) (a : List Bool) :
    (projIn ws a).length = ws.length := by
  unfold projIn; rw [List.length_map]

/-- **THE PROJECTION LEMMA**: the projected input's `i`-th bit IS the input's
bit on the support's `i`-th wire (`atIdx ws i`) — `inner` reading positions
`0 .. |ws| - 1` of the projection is exactly `inner` reading the wires of `ws`
in order. -/
theorem projIn_getD (ws : List Nat) (a : List Bool) (i : Nat) (hi : i < ws.length) :
    (projIn ws a).getD i false = a.getD (atIdx ws i) false := by
  have h1 : (projIn ws a).getD i false = atIdx (projIn ws a) i :=
    getD_atIdx (projIn ws a) i (by rw [projIn_length]; exact hi)
  have h2 : atIdx (projIn ws a) i = a.getD (atIdx ws i) false := by
    unfold projIn
    exact atIdx_map (fun w => a.getD w false) ws i hi
  rw [h1, h2]

/-- The projection congruence: two inputs agreeing on every wire of `ws` have
the same projection. -/
theorem projIn_congr (ws : List Nat) (a p : List Bool)
    (hag : ∀ w ∈ ws, a.getD w false = p.getD w false) :
    projIn ws a = projIn ws p := by
  unfold projIn
  exact map_congr (fun w => a.getD w false) (fun w => p.getD w false) ws hag

/-- The projected input for truth-table row `r`: the row's bits, MSB-first —
the canonical sub-input of row `r`. -/
def projRow (ws : List Nat) (r : Nat) : List Bool :=
  (List.range ws.length).map (fun j => rowBit ws.length r j)

theorem projRow_length (ws : List Nat) (r : Nat) :
    (projRow ws r).length = ws.length := by
  unfold projRow; rw [List.length_map, List.length_range]

theorem projRow_getD (ws : List Nat) (r : Nat) (i : Nat) (hi : i < ws.length) :
    (projRow ws r).getD i false = rowBit ws.length r i := by
  have h1 : (projRow ws r).getD i false = atIdx (projRow ws r) i :=
    getD_atIdx (projRow ws r) i (by rw [projRow_length]; exact hi)
  have h2 : atIdx (projRow ws r) i = rowBit ws.length r i := by
    unfold projRow
    rw [atIdx_map (fun j => rowBit ws.length r j) (List.range ws.length) i
      (by rw [List.length_range]; exact hi), atIdx_range ws.length i hi]
  rw [h1, h2]

/-- **THE PROJECTION IS THE TRUTH-TABLE ROW READING (PROVEN):** the projected
input of `a` on `ws` IS the canonical row input of the pattern index
`patIdx ws a` — the D4 gate's inner sees exactly the truth-table row the flat
form would consult. No distinctness needed. -/
theorem projIn_eq_projRow (ws : List Nat) (a : List Bool) :
    projIn ws a = projRow ws (patIdx ws a) := by
  refine boolList_eq_of_getD _ _ (by rw [projIn_length, projRow_length]) ?_
  intro i hi
  rw [projIn_length] at hi
  rw [projIn_getD ws a i hi, projRow_getD ws (patIdx ws a) i hi]
  show a.getD (atIdx ws i) false
      = decide ((patIdx ws a / 2 ^ (ws.length - 1 - i)) % 2 = 1)
  rw [patIdx_bit ws a i hi]
  cases hb : a.getD (atIdx ws i) false <;> simp

/-! ### 2. THE DEPTH-4 ENCODING: `D4Gate`, `Ac0D4`, the eval, the measures -/

/-- **THE DEPTH-4 GATE**: a support `wires` of DISTINCT wires (`hnodup`), an
INNER `Ac0Rich` circuit `inner` — the gate's Boolean function computed by a
depth-3 sub-circuit ON THE SUPPORT (the composition's first extra level) — and
the structural completeness constraint `hinner`: every inner gate reads only
positions `< wires.length` of the projected input (the inner reads the
projected bits at `0 .. |wires| - 1`, i.e. the wires of `wires` in order). -/
structure D4Gate : Type where
  wires : List Nat
  inner : Ac0Rich
  hinner : ∀ g ∈ inner.gates, ∀ i ∈ g.wires, i < wires.length
  hnodup : wires.Nodup

/-- **THE DEPTH-4 CLASS**: the top OR over D4 gates — `Ac0Rich`'s shape one
layer up: the OR's disjuncts are no longer flat truth-table gates but small S2
circuits. -/
inductive Ac0D4 : Type where
  | mk : List D4Gate → Ac0D4

/-- The D4 gates of a circuit (the top OR's disjuncts). -/
def Ac0D4.gates : Ac0D4 → List D4Gate
  | .mk gs => gs

/-- **THE D4 GATE'S EVALUATION**: the inner circuit's eval on the PROJECTED
input — the gate's function computed on the support bits in the wires' order. -/
def d4GateEval (G : D4Gate) (a : List Bool) : Bool :=
  evalRich G.inner (projIn G.wires a)

/-- The D4 circuit's evaluation: the top OR over the D4 gates. -/
def evalD4 (c : Ac0D4) (a : List Bool) : Bool :=
  c.gates.any (fun G => d4GateEval G a)

theorem evalD4_mk (gs : List D4Gate) (a : List Bool) :
    evalD4 (Ac0D4.mk gs) a = gs.any (fun G => d4GateEval G a) := rfl

/-- **THE D4 GATE-COUNT MEASURE** (the outer OR's fan-in, pinned exactly —
the mirror-faithful measure, what `d4_decomp` and the resistance clause
consume; the composition's price is the separate budget fragment below). -/
def d4Size (c : Ac0D4) : Nat := c.gates.length

theorem d4Size_mk (gs : List D4Gate) : d4Size (Ac0D4.mk gs) = gs.length := rfl

/-- **THE PER-GATE INNER-SIZE BUDGET** (the composition's price knob, a
separate FRAGMENT — every gate's inner circuit has `richSize ≤ b`; the
honest place the depth-4 composition is priced if the class reading demands
it; consumed by NO theorem in this file — see §C of the header). -/
def d4InnerBudget (c : Ac0D4) (b : Nat) : Prop :=
  ∀ G ∈ c.gates, richSize G.inner ≤ b

/-- **THE SUPPORT-w FRAGMENT** (the S2 fragment verbatim): every D4 gate's
support has at most `w` wires. -/
def d4SupportW (c : Ac0D4) (w : Nat) : Prop := ∀ G ∈ c.gates, G.wires.length ≤ w

/-- **THE FULL-WIDTH FRAGMENT** (the S2 fragment verbatim): every D4 gate
reads only wires `< n`. -/
def d4Width (n : Nat) (c : Ac0D4) : Prop :=
  ∀ G ∈ c.gates, ∀ i ∈ G.wires, i < n

/-- **THE D4 RESISTANCE CLAUSE** (the S2 clause over the D4 encoding, the
support-w full-width fragment with the per-gate inner budget b, at the
gate-count measure): every D4 circuit of d4Size `s` with inner budget `b`,
support ≤ `w`, reading only wires `< n`, errs on SOME certificate point. -/
def ResistsD4 (cert : List (List Bool)) (s b w n : Nat) : Prop :=
  ∀ c : Ac0D4, d4Size c = s → d4InnerBudget c b → d4SupportW c w → d4Width n c →
    ∃ a ∈ cert, evalD4 c a ≠ satOfBits a

/-- **THE D4 CORRECTED INVARIANT** (the three clauses verbatim, mirroring
`B5F.CertInvAC0` at the D4 measure): uniform length, `MutuallySep`, and the
resistance clause at the D4 measure over the support-w full-width fragment
with the per-gate inner budget b (`ResistsD4 cert s b w n`). -/
def CertInvD4 (s b w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsD4 cert s b w n

/-- **THE D4 WINDOW FORM** (mirroring `B5F.TrackInvAC0`; the fragments `b`,
`w` are existential components the bases fix): there is an inner budget, a
width, a support bound, and a certificate carrying the D4 invariant at rung s. -/
def TrackInvD4 (s : Nat) : Prop :=
  ∃ (b w n : Nat) (cert : List (List Bool)), CertInvD4 s b w n cert

/-- **THE PAIR CIRCUIT** (the spec's `G :::: rest` at depth 4): one D4 head
gate + the rest's gates. -/
def pairD4 (G : D4Gate) (rest : Ac0D4) : Ac0D4 := Ac0D4.mk (G :: rest.gates)

/-- The pair circuit's evaluation: the new gate's value OR the rest's —
`evalRich_pairCirc`'s D4 analogue, definitional. -/
theorem evalD4_pairD4 (G : D4Gate) (rest : Ac0D4) (a : List Bool) :
    evalD4 (pairD4 G rest) a = (d4GateEval G a || evalD4 rest a) := rfl

/-- **THE EXACT DECOMPOSITION (PROVEN, `rich_decomp`'s D4 mirror):** an
(s+1)-gate D4 circuit IS one head D4-gate + an exactly-s-gate rest — `Ac0D4`
is a flat gate list, so the decomposition mirrors the DNF's `t :: rest` and
`rich_decomp` mechanically, and no sub-size / padding case arises. -/
theorem d4_decomp (c : Ac0D4) (s : Nat) (hsize : d4Size c = s + 1) :
    ∃ (G : D4Gate) (rest : Ac0D4),
      c = Ac0D4.mk (G :: rest.gates) ∧ d4Size rest = s := by
  revert hsize
  cases c with
  | mk gs =>
    intro hsize
    cases gs with
    | nil =>
      exfalso
      simp only [d4Size_mk, List.length_nil] at hsize
      omega
    | cons G gs' =>
      refine ⟨G, Ac0D4.mk gs', rfl, ?_⟩
      simp only [d4Size_mk, List.length_cons] at hsize
      simp only [d4Size_mk]
      omega

/-! ### 3. THE TWO-LAYER CONGRUENCE (the mirror's heart, PROVEN) -/

/-- **THE D4 GATE'S CONGRUENCE (the two-layer per-gate half, PROVEN):** a D4
gate whose OUTER support is locked at depth `h` fires identically on two
inputs agreeing on the first `h` bits — proved BY THE BANKED S2 ENGINE:
the outer agreement → the projected inputs agree pointwise on the first
`|wires|` positions (`projIn_getD` + `atIdx_mem`, the lock supplying
`a.getD (atIdx wires i) = p.getD (atIdx wires i)`) → the inner evals agree
(`evalRich_congr_head` at head depth `|wires|`, riding the structural
constraint `hinner` — the inner layer needs NO placement hypothesis of its
own: the projection discharges it). -/
theorem d4GateEval_congr (G : D4Gate) (a p : List Bool) (h : Nat)
    (hagree : ∀ i : Nat, i < h → a.getD i false = p.getD i false)
    (hlock : ∀ i ∈ G.wires, i < h) :
    d4GateEval G a = d4GateEval G p := by
  have hprojag : ∀ i : Nat, i < G.wires.length →
      (projIn G.wires a).getD i false = (projIn G.wires p).getD i false := by
    intro i hi
    rw [projIn_getD G.wires a i hi, projIn_getD G.wires p i hi]
    exact hagree (atIdx G.wires i) (hlock _ (atIdx_mem G.wires i hi))
  unfold d4GateEval
  exact B5F.evalRich_congr_head G.wires.length (projIn G.wires a) (projIn G.wires p)
    G.inner hprojag G.hinner

/-- The per-gate-list congruence under the outer head-lock —
`evalGates_congr`'s D4 mirror. -/
theorem evalGatesD4_congr (h : Nat) (a p : List Bool) : ∀ (gs : List D4Gate),
    (∀ i : Nat, i < h → a.getD i false = p.getD i false) →
    (∀ G ∈ gs, ∀ i ∈ G.wires, i < h) →
    gs.any (fun G => d4GateEval G a) = gs.any (fun G => d4GateEval G p) := by
  intro gs
  induction gs with
  | nil => intro _ _; rfl
  | cons G gs' ih =>
    intro hag hlock
    show (d4GateEval G a || gs'.any (fun x => d4GateEval x a))
        = (d4GateEval G p || gs'.any (fun x => d4GateEval x p))
    have hgm : d4GateEval G a = d4GateEval G p :=
      d4GateEval_congr G a p h hag (fun i hi => hlock G (by simp) i hi)
    rw [hgm, ih hag
      (fun GG hg i hi => hlock GG (by rw [List.mem_cons]; exact Or.inr hg) i hi)]

/-- **THE TWO-LAYER TRANSFER ENGINE, PROVEN (the mirror's `evalRich_congr_head`):**
a depth-4 circuit whose every gate's OUTER support reads only wires `< h`
evaluates identically on two inputs agreeing on the first `h` bits. The
head depth `h` is a free parameter (the certified head), never a flat claim.
The INNER layer enters through the projection only — the placement condition
at depth 4 is the OUTER lock alone (the evolution datum, §F of the header). -/
theorem evalD4_congr_head (h : Nat) (a p : List Bool) (c : Ac0D4)
    (hagree : ∀ i : Nat, i < h → a.getD i false = p.getD i false)
    (hlock : ∀ G ∈ c.gates, ∀ i ∈ G.wires, i < h) :
    evalD4 c a = evalD4 c p := by
  revert hagree hlock
  cases c with
  | mk gs =>
    intro hagree hlock
    exact evalGatesD4_congr h a p gs hagree hlock

/-! ### 4. THE MIRROR (the class-containment datum, PROVEN): every D4 gate
IS a flat truth-table gate -/

/-- The truth table the D4 gate's inner computes: one entry per support row,
read off the inner's value on the row's canonical projected input (`projRow`
— exactly the projection, by `projIn_eq_projRow`). -/
def ttOf (G : D4Gate) : List Bool :=
  (List.range (2 ^ G.wires.length)).map (fun r => evalRich G.inner (projRow G.wires r))

theorem ttOf_length (G : D4Gate) : (ttOf G).length = 2 ^ G.wires.length := by
  unfold ttOf; rw [List.length_map, List.length_range]

theorem getD_map_range (f : Nat → Bool) (m r : Nat) (hr : r < m) :
    ((List.range m).map f).getD r false = f r := by
  have h1 : ((List.range m).map f).getD r false = atIdx ((List.range m).map f) r :=
    getD_atIdx ((List.range m).map f) r
      (by rw [List.length_map, List.length_range]; exact hr)
  rw [h1, atIdx_map f (List.range m) r (by rw [List.length_range]; exact hr),
    atIdx_range m r hr]

theorem ttOf_getD (G : D4Gate) (r : Nat) (hr : r < 2 ^ G.wires.length) :
    (ttOf G).getD r false = evalRich G.inner (projRow G.wires r) := by
  unfold ttOf; exact getD_map_range _ _ r hr

/-- **THE MIRROR GATE**: the D4 gate's flat truth-table form — same support,
the table `ttOf G`. -/
def mirrorGate (G : D4Gate) : MidRich :=
  MidRich.mk G.wires (ttOf G) (ttOf_length G) G.hnodup

theorem mirrorGate_wires (G : D4Gate) : (mirrorGate G).wires = G.wires := rfl
theorem mirrorGate_tt (G : D4Gate) : (mirrorGate G).tt = ttOf G := rfl

/-- **THE PER-GATE MIRROR IDENTITY (PROVEN, on ALL inputs):** the D4 gate's
eval IS its flat truth-table gate's eval — the projection IS the truth-table
row reading (`projIn_eq_projRow`), so the inner circuit's computation of the
gate's function on the support collapses to the `ttOf` table lookup. THE
CLASS DATUM: at the truth-table-gate pricing, a depth-4 gate computes
exactly what some S2 gate computes. -/
theorem d4GateEval_eq_midEvalR (G : D4Gate) (a : List Bool) :
    d4GateEval G a = midEvalR (mirrorGate G) a := by
  unfold d4GateEval
  show evalRich G.inner (projIn G.wires a)
      = (mirrorGate G).tt.getD (patIdx (mirrorGate G).wires a) false
  rw [mirrorGate_tt, mirrorGate_wires, projIn_eq_projRow,
    ttOf_getD G (patIdx G.wires a) (patIdx_lt G.wires a)]

/-- The circuit-level mirror: the S2 circuit of the D4 gates' mirror gates. -/
def mirrorCirc (c : Ac0D4) : Ac0Rich := Ac0Rich.mk (c.gates.map mirrorGate)

theorem richSize_mirrorCirc (c : Ac0D4) : richSize (mirrorCirc c) = d4Size c := by
  cases c with
  | mk gs =>
    show (gs.map mirrorGate).length = gs.length
    rw [List.length_map]

/-- **THE CIRCUIT-LEVEL MIRROR IDENTITY (PROVEN, on ALL inputs):** every D4
circuit is computed, identically, by an S2 rich circuit of the SAME gate
count, the SAME support bound, and the SAME width — the depth-4 class at the
gate-count measure is functionally contained in the S2 class (the composition's
first extra layer is PRICED — `d4InnerBudget` — not class-widening; see §C of
the header). -/
theorem evalD4_eq_evalRich_mirror (c : Ac0D4) (a : List Bool) :
    evalD4 c a = evalRich (mirrorCirc c) a := by
  cases c with
  | mk gs =>
    show gs.any (fun G => d4GateEval G a)
        = (gs.map mirrorGate).any (fun g => midEvalR g a)
    rw [any_map mirrorGate (fun g => midEvalR g a) gs]
    exact any_congr (fun G => d4GateEval G a)
      (fun x => midEvalR (mirrorGate x) a) gs (fun G _ => d4GateEval_eq_midEvalR G a)

/-- **THE RESISTANCE TRANSPORT (PROVEN — the S2 resistance clause implies the
D4 resistance clause at the same (s, w), ANY inner budget `b`):** the mirror
carries the D4 circuit into the S2 fragment verbatim (`richSize_mirrorCirc`,
same supports, same wires), and the err point transports through the eval
identity. THE D4 BASE'S HONEST STATUS: this is why the D4 base's resistance
IS bankable without a new receipt — the S2 base transports through here
(`trackInvD4_one` below). -/
theorem resistsD4_of_resistsRich (cert : List (List Bool)) (s b w n : Nat)
    (h : ResistsRich cert s w n) : ResistsD4 cert s b w n := by
  intro c hs hbud hsup hwidth
  have hsize : richSize (mirrorCirc c) = s := by rw [richSize_mirrorCirc]; exact hs
  have hsupp : richSupportW (mirrorCirc c) w := by
    intro g hg
    obtain ⟨G, hG, hge⟩ := List.mem_map.mp hg
    rw [← hge, mirrorGate_wires]
    exact hsup G hG
  have hwid : richWidth n (mirrorCirc c) := by
    intro g hg i hi
    obtain ⟨G, hG, hge⟩ := List.mem_map.mp hg
    rw [← hge, mirrorGate_wires] at hi
    exact hwidth G hG i hi
  obtain ⟨a, ha, hne⟩ := h (mirrorCirc c) hsize hsupp hwid
  exact ⟨a, ha, by rw [evalD4_eq_evalRich_mirror]; exact hne⟩

/-! ### 5. THE D4 ERRS-SET AND THE DEFEATS NOTIONS -/

/-- **THE D4 DEFEATS NOTION** (`defeats3`'s D4 mirror, verbatim modulo
`evalD4`): a D4 circuit DEFEATS the certificate when it classifies every
point of cert correctly. -/
def defeats4 (cert : List (List Bool)) (c : Ac0D4) : Prop :=
  ∀ a ∈ cert, evalD4 c a = satOfBits a

/-- **THE ERRS-FORM** (the pricing text's ∃-reading, verbatim): the circuit
errs on SOME certificate point. -/
def errsOn4 (cert : List (List Bool)) (c : Ac0D4) : Prop :=
  ∃ a ∈ cert, evalD4 c a ≠ satOfBits a

/-- **THE CONSTRUCTIVE DICHOTOMY (PROVEN, `defeats3_or_witness3`'s D4
mirror):** a D4 circuit either defeats cert or cert witnesses an error on it
— the witness is found along cert's spine, no classical choice. -/
theorem defeats4_or_witness4 (cert : List (List Bool)) (c : Ac0D4) :
    defeats4 cert c ∨ errsOn4 cert c := by
  unfold defeats4 errsOn4
  induction cert with
  | nil => exact Or.inl fun a ha => by simp at ha
  | cons c' cs ih =>
    by_cases hb : evalD4 c c' = satOfBits c'
    · rcases ih with hcor | ⟨a, ha, hne⟩
      · refine Or.inl fun b hb2 => ?_
        rcases List.mem_cons.mp hb2 with rfl | hb2'
        · exact hb
        · exact hcor b hb2'
      · exact Or.inr ⟨a, by simp [ha], hne⟩
    · exact Or.inr ⟨c', by simp, hb⟩

/-- **THE D4 ERRS-SET** `E(rest)` of the D4 circuit `rest` on the certificate
`cert`: the points of cert where `rest`'s evaluation disagrees with the
point's label — `errsSetAC0`'s D4 mirror, verbatim modulo `evalD4`. -/
def errsSetD4 (c : Ac0D4) (cert : List (List Bool)) : List (List Bool) :=
  cert.filter (fun a => evalD4 c a != satOfBits a)

/-- Errs-set membership, forward. -/
theorem mem_errsSetD4 {cert : List (List Bool)} {rest : Ac0D4} {a : List Bool}
    (ha : a ∈ cert) (herr : evalD4 rest a ≠ satOfBits a) :
    a ∈ errsSetD4 rest cert := by
  refine List.mem_filter.mpr ⟨ha, ?_⟩
  show (evalD4 rest a != satOfBits a) = true
  cases hb : evalD4 rest a <;> cases hc : satOfBits a
  · rw [hb, hc] at herr; exact absurd rfl herr
  · rfl
  · rfl
  · rw [hb, hc] at herr; exact absurd rfl herr

/-- Errs-set membership, backward. -/
theorem errsSetD4_mem {cert : List (List Bool)} {rest : Ac0D4} {a : List Bool}
    (h : a ∈ errsSetD4 rest cert) : a ∈ cert ∧ evalD4 rest a ≠ satOfBits a := by
  have hmem := List.mem_filter.mp h
  refine ⟨hmem.1, fun he => ?_⟩
  have hpb : (evalD4 rest a != satOfBits a) = true := hmem.2
  rw [he] at hpb
  cases hc : satOfBits a <;> rw [hc] at hpb <;> exact absurd hpb (by simp)

/-- **THE D4 ERRS-SET IS NEVER EMPTY ON A RESISTING CERTIFICATE (PROVEN,
`errsSetAC0_nonempty`'s D4 mirror):** rung s's resistance clause restated
pointwise — every s-gate D4 circuit on the support-w full-width fragment with
inner budget b has a nonempty errs-set on a resisting certificate. -/
theorem errsSetD4_nonempty (cert : List (List Bool)) (s b w n : Nat)
    (hres : ResistsD4 cert s b w n) (rest : Ac0D4) (hsize : d4Size rest = s)
    (hbud : d4InnerBudget rest b) (hsup : d4SupportW rest w)
    (hwidth : d4Width n rest) :
    errsSetD4 rest cert ≠ [] := by
  intro hnil
  obtain ⟨a, ha, herr⟩ := hres rest hsize hbud hsup hwidth
  have hmem : a ∈ errsSetD4 rest cert := mem_errsSetD4 ha herr
  rw [hnil] at hmem
  simp at hmem

/-! ### 6. CONDITION F AT D4: the gadget = the D4 gate -/

/-- **THE D4 GATE COVER** (the union-of-subcubes cover, one layer up): the
head D4 gate label-covers the errs-set of `rest` on `cert` — at every point
where `rest` errs, the gate FIRES exactly to the point's label. -/
def coversE4 (G : D4Gate) (rest : Ac0D4) (cert : List (List Bool)) : Prop :=
  ∀ a ∈ errsSetD4 rest cert, d4GateEval G a = satOfBits a

/-- **defPairF4 — CONDITION F AT D4** on the pair `(G, rest)` against `cert`
at rung `s`: `rest` has exactly `s` gates, and the pair circuit `G :::: rest`
DEFEATS `cert`. (`defPairF3`'s D4 mirror, verbatim modulo the D4 notions.) -/
def defPairF4 (cert : List (List Bool)) (s : Nat) (G : D4Gate) (rest : Ac0D4) : Prop :=
  d4Size rest = s ∧ defeats4 cert (pairD4 G rest)

/-- **THE BICONDITIONAL'S CONS-SHAPE (PROVEN, `defeats3_cons_iff`'s D4
mirror):** the pair circuit defeats cert iff, at every point of cert, either
the new gate alone already carries the point's label, or the gate is refused
there and `rest` was already correct. -/
theorem defeats4_cons_iff (cert : List (List Bool)) (G : D4Gate) (rest : Ac0D4) :
    defeats4 cert (pairD4 G rest) ↔
      ∀ a ∈ cert, (d4GateEval G a = true ∧ satOfBits a = true) ∨
                  (d4GateEval G a = false ∧ evalD4 rest a = satOfBits a) := by
  constructor
  · intro h a ha
    have hpt : (d4GateEval G a || evalD4 rest a) = satOfBits a := by
      have h0 := h a ha
      rwa [evalD4_pairD4] at h0
    cases hs : satOfBits a
    · cases ht : d4GateEval G a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · rw [ht, hs] at hpt
        simp at hpt
    · cases ht : d4GateEval G a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · exact Or.inl ⟨rfl, rfl⟩
  · intro h a ha
    have hpt := h a ha
    rw [evalD4_pairD4]
    rcases hpt with ⟨ht, hs⟩ | ⟨ht, hd⟩
    · rw [ht, hs]
      rfl
    · rw [ht]
      simp only [Bool.false_or]
      exact hd

/-- **CONDITION F AT D4, FORWARD DIRECTION (PROVEN):** a pair satisfying
`defPairF4` label-covers the errs-set. -/
theorem defPairF4_coversE4 {cert : List (List Bool)} {s : Nat} {G : D4Gate}
    {rest : Ac0D4} (h : defPairF4 cert s G rest) : coversE4 G rest cert := by
  have hdef : defeats4 cert (pairD4 G rest) := h.2
  intro a ha
  obtain ⟨hac, herr⟩ := errsSetD4_mem ha
  rcases (defeats4_cons_iff cert G rest).mp hdef a hac with ⟨ht, hs⟩ | ⟨ht, hd⟩
  · rw [ht, hs]
  · exact absurd hd herr

/-- **CONDITION F AT D4, CONVERSE DIRECTION (PROVEN, with the exact side
clauses — the two glosses' D4 forms):** if the gate `G` label-covers
`E(rest)`, over-fires on no FALSE point of cert where `rest` was already
correct, and `E(rest)` carries no unrepairable OFF-err, then the pair circuit
defeats cert.

THE GLOSSES' STATUS (the honest ledger, carried): both glosses are HYPOTHESES
here — they close the backward direction exactly as the S0/S2 glosses close
their backward directions; what does NOT close (named, not proven): the
DISCHARGE of the glosses for the census rows' actual gates — the discharge is
census-gated and stays open (the depth-4 census does not exist yet; the
placement-evolution datum §F is what this instrument generates for it). -/
theorem coversE4_defeats_of_noOver {cert : List (List Bool)} {G : D4Gate}
    {rest : Ac0D4}
    (hcov : coversE4 G rest cert)
    (hno : ∀ a ∈ cert, satOfBits a = false → evalD4 rest a = false →
      d4GateEval G a = false)
    (hun : ∀ a ∈ errsSetD4 rest cert, satOfBits a = true) :
    defeats4 cert (pairD4 G rest) := by
  intro a ha
  rw [evalD4_pairD4]
  by_cases hmemE : a ∈ errsSetD4 rest cert
  · have hlab : d4GateEval G a = satOfBits a := hcov a hmemE
    have hT : satOfBits a = true := hun a hmemE
    rw [hlab, hT]
    rfl
  · have hcorr : evalD4 rest a = satOfBits a := by
      by_cases heq : evalD4 rest a = satOfBits a
      · exact heq
      · exact absurd (mem_errsSetD4 ha heq) hmemE
    rw [hcorr]
    cases hl : satOfBits a
    · have h0 : d4GateEval G a = false := hno a ha hl (hcorr.trans hl)
      rw [h0]
      rfl
    · cases ht : d4GateEval G a <;> rfl

/-- **THE EXACT COMBINED BICONDITIONAL (PROVEN, `defPairF3_iff`'s D4 mirror):**
`defPairF4 cert s G rest` holds iff the size bookkeeping holds, the gate
label-covers `E(rest)`, AND the two glosses hold — the full two-sided form,
with the glosses as explicit conjuncts. The D4 form closes exactly as far as
the S2 form closes — no more, no less; the glosses' discharge is NOT claimed. -/
theorem defPairF4_iff (cert : List (List Bool)) (s : Nat) (G : D4Gate)
    (rest : Ac0D4) :
    defPairF4 cert s G rest ↔
      d4Size rest = s ∧ coversE4 G rest cert ∧
      (∀ a ∈ cert, satOfBits a = false → evalD4 rest a = false →
        d4GateEval G a = false) ∧
      (∀ a ∈ errsSetD4 rest cert, satOfBits a = true) := by
  constructor
  · intro h
    refine ⟨h.1, defPairF4_coversE4 h, ?_, ?_⟩
    · intro a ha hF2 hrest
      rcases (defeats4_cons_iff cert G rest).mp h.2 a ha with ⟨ht, hs⟩ | ⟨ht, hd⟩
      · exact Bool.noConfusion (hs.symm.trans hF2)
      · exact ht
    · intro a ha
      obtain ⟨hac, herr⟩ := errsSetD4_mem ha
      rcases (defeats4_cons_iff cert G rest).mp h.2 a hac with ⟨ht, hs⟩ | ⟨ht, hd⟩
      · exact hs
      · exact absurd hd herr
  · rintro ⟨hsize, hcov, hno, hun⟩
    exact ⟨hsize, coversE4_defeats_of_noOver hcov hno hun⟩

/-! ### 7. THE PLACEMENT CONDITION AT D4 (the honest D1-analogue, one layer up) -/

/-!
THE DEPTH-CONDITIONAL FORM (never flat): every placement predicate is
parameterized by the tower depth `k` (the head length `2 * k`), per the
ladder discipline and the S2 rows.

THE EVOLUTION DATUM (what this instrument generates — §F of the header):
at depth 3 the lock is per-gate wire support (`B5F.HeadLockedAtS2 (2 * k) n
g`); at depth 4 the lock is per-gate OUTER support only — the inner layer is
lock-free BY FORM (the projection + the engine `evalD4_congr_head` make the
inner agreement automatic, so no inner hypothesis enters). The depth-4
condition is WEAKER in form than the depth-3 one, and the open empirical
question it generates: does the weaker dodge still leave (F4)-pairs at all?
The depth-4 escape shape AWAITS THE DEPTH-4 CENSUS (the falsifier-forward
note: a depth-4 cover gate reading wires ≥ 2k at a sampled k where NO k
survives the dodge would kill the placement hypothesis outright — a banked
negative when found; the H-TRANS-at-depth-4 falsifier of the pricing's §2(a)
is carried alongside). No depth-4 row is claimed or generated here.

THE LIFTED ESCAPE EXHIBIT (banked, kernel-checked): the depth-3 escape gate
LIFTS verbatim to a depth-4 gate — same support `[1, 7]`, same function
(`escapeGateD4_eval`), same past-tip reading (`escapeGateD4_reads_past_tip`).
The exhibit shows the dodge is not vacuous (it still excludes a REAL gate);
it is NOT a depth-4 census row.
-/

/-- **THE D4 HEAD-LOCK (the placement condition's gate predicate, one layer
up):** a D4 gate is head-locked at depth `h` when its OUTER support reads
only wires `< h` — the inner layer is lock-free by form (see above). -/
def HeadLockedAtD4 (h n : Nat) (G : D4Gate) : Prop := ∀ w ∈ G.wires, w < h

/-- **THE DEEPEST OUTER WIRE A D4 GATE READS** (FILTERS, computable) —
`gateMaxWire`'s D4 mirror: the census instrument for the depth-4 evolution
rows (`P_gate_deepest_wire_read` at depth 4). -/
def d4GateMaxWire (G : D4Gate) : Nat := G.wires.foldr Nat.max 0

/-- **STRUCTURAL HELPER D2' AT D4 — THE REPAIRING GATE'S HEAD-LOCK
(HYPOTHESIS-FORM, NOT A THEOREM — the datum is empirical; the depth-4 census
awaits).** For every (F4)-pair, the repairing gate `G` is head-locked at the
tower tip's depth `2 * k`. The FALSIFIER-FORWARD note: a depth-4 cover gate
reading wires ≥ 2k at a sampled k where no k survives the dodge falsifies
this outright (banked negative when found). -/
def TailHeadLockedD4 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
    defPairF4 cert s G rest → HeadLockedAtD4 (2 * k) n G

/-- **STRUCTURAL HELPER D1' AT D4 — THE TAIL GATES' HEAD-LOCK (HYPOTHESIS-FORM,
NOT A THEOREM).** Every gate of every s-gate rest is head-locked at the tip's
depth `2 * k` — `RestHeadLockedS2`'s D4 mirror, over the outer supports. -/
def RestHeadLockedD4 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (rest : Ac0D4), d4Size rest = s →
    ∀ RG ∈ rest.gates, HeadLockedAtD4 (2 * k) n RG

/-- **THE PAIR HEAD-LOCK (HYPOTHESIS-FORM):** every gate of every (F4)-pair —
the repairing gate AND the tail's gates — is head-locked at the tip's depth
`2 * k`. This is the form the misclassification transfer consumes. -/
def PairHeadLockedD4 (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
    defPairF4 cert s G rest →
    ∀ GG ∈ G :: rest.gates, HeadLockedAtD4 (2 * k) n GG

/-- **THE COMPOSITION BRIDGE (PROVEN, `pairHeadLockedS2_of_parts`'s D4
mirror):** the two hypothesis-forms compose into the pair head-lock. -/
theorem pairHeadLockedD4_of_parts (cert : List (List Bool)) (s n k : Nat)
    (hrest : RestHeadLockedD4 cert s n k) (hrep : TailHeadLockedD4 cert s n k) :
    PairHeadLockedD4 cert s n k := by
  intro G rest hsize hF GG hGG
  rcases List.mem_cons.mp hGG with rfl | hGG'
  · exact hrep _ rest hsize hF
  · exact hrest rest hsize GG hGG'

/-! #### THE ESCAPE EXHIBIT AT DEPTH 4, BY EXACT LIFT (kernel-checked data)

The depth-3 escape gate (`B5F.escapeGate`: wires `[1, 7]`, truth table
`[f, f, t, f]`, reading wire 7 > 6 = two_k_deep at the n = 8 tip's depth
k = 3) lifts VERBATIM to a depth-4 gate: the same support `[1, 7]`, with the
inner depth-3 circuit carrying the SAME truth table over the projection (the
gate's function is unchanged — `escapeGateD4_eval`). The exhibit banks the
honest datum that the depth-4 dodge still excludes a REAL gate; it is NOT a
depth-4 census row (the depth-4 escape shape awaits the depth-4 census). -/

/-- The lifted escape's inner gate: the escape truth table over the 2-wire
projection (local positions `0, 1`). -/
def escapeInnerGate2 : MidRich :=
  MidRich.mk [0, 1] [false, false, true, false] (by norm_num) (by simp)

theorem escapeInnerGate2_tt : escapeInnerGate2.tt = [false, false, true, false] := rfl
theorem escapeInnerGate2_wires : escapeInnerGate2.wires = [0, 1] := rfl

/-- The lifted escape's inner circuit. -/
def escapeInner : Ac0Rich := Ac0Rich.mk [escapeInnerGate2]

theorem escapeInner_gates : escapeInner.gates = [escapeInnerGate2] := rfl

theorem escapeInner_eval (a : List Bool) :
    evalRich escapeInner (projIn [1, 7] a) = midEvalR escapeInnerGate2 (projIn [1, 7] a) := by
  unfold evalRich escapeInner
  exact any_singleton escapeInnerGate2 (fun g => midEvalR g (projIn [1, 7] a))

/-- The projection's pattern index IS the escape gate's pattern index — the
projection `[a₁, a₇]` read MSB-first over `[0, 1]` equals the original wires
`[1, 7]` read MSB-first. -/
theorem patIdx_proj_pair (a : List Bool) :
    patIdx [0, 1] (projIn [1, 7] a) = patIdx [1, 7] a := by
  have hpa : (projIn [1, 7] a).getD 0 false = a.getD 1 false :=
    projIn_getD [1, 7] a 0 (by simp)
  have hpb : (projIn [1, 7] a).getD 1 false = a.getD 7 false :=
    projIn_getD [1, 7] a 1 (by simp)
  show (if (projIn [1, 7] a).getD 0 false then 1 else 0) * 2 ^ 1
      + ((if (projIn [1, 7] a).getD 1 false then 1 else 0) * 2 ^ 0 + 0)
    = (if a.getD 1 false then 1 else 0) * 2 ^ 1
      + ((if a.getD 7 false then 1 else 0) * 2 ^ 0 + 0)
  rw [hpa, hpb]

theorem escapeGateD4_hinner : ∀ g ∈ escapeInner.gates, ∀ i ∈ g.wires,
    i < [1, 7].length := by
  intro g hg i hi
  rw [escapeInner_gates] at hg
  rcases List.mem_cons.mp hg with hge | habs
  · subst hge
    rw [escapeInnerGate2_wires] at hi
    rcases List.mem_cons.mp hi with rfl | habs
    · norm_num
    · simp at habs
      have h2 : ([1, 7] : List Nat).length = 2 := rfl
      rw [h2]
      omega
  · simp at habs

/-- **THE LIFTED ESCAPE GATE AT DEPTH 4** (the exhibit): support `[1, 7]`,
inner = the escape truth table over the projection. -/
def escapeGateD4 : D4Gate := D4Gate.mk [1, 7] escapeInner escapeGateD4_hinner (by simp)

theorem escapeGate_tt : B5F.escapeGate.tt = [false, false, true, false] := rfl
theorem escapeGate_wires : B5F.escapeGate.wires = [1, 7] := rfl

/-- **THE LIFT IS EXACT (PROVEN):** the depth-4 escape exhibit computes
EXACTLY the depth-3 escape gate's function, on every input — the depth-3
escape lifts to depth 4 verbatim. -/
theorem escapeGateD4_eval (a : List Bool) :
    d4GateEval escapeGateD4 a = midEvalR B5F.escapeGate a := by
  show evalRich escapeInner (projIn [1, 7] a) = midEvalR B5F.escapeGate a
  rw [escapeInner_eval]
  show escapeInnerGate2.tt.getD (patIdx escapeInnerGate2.wires (projIn [1, 7] a)) false
      = B5F.escapeGate.tt.getD (patIdx B5F.escapeGate.wires a) false
  rw [escapeInnerGate2_tt, escapeInnerGate2_wires, escapeGate_tt, escapeGate_wires,
    patIdx_proj_pair]

/-- The lifted escape's deepest outer wire IS 7 — the depth-3 datum
`P_gate_deepest_wire_read = 7` carried verbatim by the lift. -/
theorem escapeGateD4_maxWire : d4GateMaxWire escapeGateD4 = 7 := by
  unfold d4GateMaxWire escapeGateD4
  rfl

/-- **THE ESCAPE SHAPE, REALIZED AT DEPTH 4 BY THE LIFT (PROVEN):** the
lifted escape gate is NOT head-locked at the tip's depth 6 — it reads wire
7 ≥ 6, the beyond-tip reading the depth-4 placement condition must exclude.
The exclusion is `HeadLockedAtD4`'s own form. NOT a depth-4 census row: the
depth-4 escape shape awaits the depth-4 census (§F of the header). -/
theorem escapeGateD4_reads_past_tip : ¬ HeadLockedAtD4 6 8 escapeGateD4 := by
  intro hall
  have h7 : 7 < 6 := hall 7 (by simp [escapeGateD4])
  omega

/-! #### THE MISCLASSIFICATION TRANSFER AT D4 (the conditional hard half) -/

/-- **THE D4 MISCLASSIFICATION, CONDITIONALLY CLOSED (PROVEN,
`misclassR_of_pairLock`'s D4 mirror):** for an (F4)-pair `(G, rest)` — which
by `defPairF4`'s second clause DEFEATS cert, hence says TRUE on the ON tip
a ∈ cert — whose every gate's outer support is head-locked at the certified
head h, the TWO-LAYER engine (`evalD4_congr_head`) forces the pair to say
TRUE on every point p agreeing with the tip on the first h bits; since the
entering point is OFF, the pair errs on p: exactly the selection's
misclassification clause. No length hypotheses: the getD form. -/
theorem misclassD4_of_pairLock (cert : List (List Bool)) (s : Nat) (p a : List Bool)
    (G : D4Gate) (rest : Ac0D4) (h : Nat)
    (hA : a ∈ cert) (haT : satOfBits a = true) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < h → p.getD i false = a.getD i false)
    (hlock : ∀ GG ∈ (pairD4 G rest).gates, ∀ i ∈ GG.wires, i < h)
    (hF : defPairF4 cert s G rest) :
    evalD4 (pairD4 G rest) p ≠ satOfBits p := by
  have hfire : evalD4 (pairD4 G rest) a = satOfBits a := hF.2 a hA
  rw [haT] at hfire
  have hpT : evalD4 (pairD4 G rest) p = true :=
    ((evalD4_congr_head h a p (pairD4 G rest)
      (fun i hi => (hagree i hi).symm) hlock).symm.trans hfire)
  rw [hoff, hpT]
  exact fun h2 => Bool.noConfusion h2

/-- **THE DATA-MATCHED WRAPPER, ARBITRARY-HEAD FORM (PROVEN):** the D4
selection obligation's condition, exactly in the data-matched shape —
`selAC0_dataMatched_gen`'s D4 mirror. The conclusion is EXACTLY the `hF`
clause `certInvD4_extend` consumes. -/
theorem selD4_dataMatched_gen (cert : List (List Bool)) (s b w n h : Nat)
    (p a : List Bool)
    (hcert : CertInvD4 s b w n cert)
    (hlock : ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
      defPairF4 cert s G rest →
      ∀ GG ∈ (pairD4 G rest).gates, ∀ i ∈ GG.wires, i < h)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < h → p.getD i false = a.getD i false) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
        defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p := by
  refine ⟨hfresh, hplen, fun G rest hsize hF => ?_⟩
  refine misclassD4_of_pairLock cert s p a G rest h ha haT hoff hagree ?_ hF
  intro GG hGG i hi
  exact hlock G rest hsize hF GG hGG i hi

/-- **THE DATA-MATCHED WRAPPER, k-FORM (PROVEN):** the reformulated target at
the data's own parameterization — the certified head is the tower tip's depth
`2 * k`, the pair head-lock is the HYPOTHESIS-form `PairHeadLockedD4`, and
the per-entering-point head-agreement supplies the congruence at 2k. NO
depth-4 row is claimed: the pair head-lock's status at depth 4 awaits the
depth-4 census (the falsifier-forward note in §7's intro). -/
theorem selD4_dataMatched (cert : List (List Bool)) (s b w n k : Nat) (p a : List Bool)
    (hcert : CertInvD4 s b w n cert)
    (hpair : PairHeadLockedD4 cert s n k)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < 2 * k → p.getD i false = a.getD i false) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
        defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p :=
  selD4_dataMatched_gen cert s b w n (2 * k) p a hcert
    (fun G rest hsize hF GG hGG i hi => hpair G rest hsize hF GG hGG i hi)
    ha haT hfresh hplen hoff hagree

/-! ### 8. THE D4 INVARIANT AND THE STEP (the `certInvAC0_extend` analogue) -/

/-- **THE ONE-POINT STEP, CLOSED GIVEN THE SELECTION (PROVEN —
`certInvAC0_extend`'s D4 mirror, verbatim in shape):** the extended
certificate `cert ++ [p]` carries the D4 invariant at rung s + 1.
- (Uniformity) from cert's clause plus `hplen` — verbatim.
- (Separation, C1) FREE: `Step.offSeparated_of_ne` + `Step.sep_extend_last`,
  the kernel-checked Block4 wiring, reused verbatim.
- (Resistance, C2-side) the dichotomy `defeats4_or_witness4`: writing the
  (s+1)-gate D4 circuit as one head gate + an exactly-s rest (`d4_decomp`),
  either it errs on cert (the old certificate witnesses the error) or it
  DEFEATS cert — i.e. `(G, rest)` is an (F4)-pair, and the hypothesis `hF`
  (the selection's load) makes p the witness. The inner budget b is carried
  through unchanged (the transfer consumes it not). -/
theorem certInvD4_extend (cert : List (List Bool)) (s b w n : Nat) (p : List Bool)
    (hcert : CertInvD4 s b w n cert)
    (hp : p ∉ cert) (hplen : p.length = n)
    (hF : ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
      defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p) :
    CertInvD4 (s + 1) b w n (cert ++ [p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · refine Step.sep_extend_last cert hcert.2.1 p (fun b2 hb => ?_)
    refine Step.offSeparated_of_ne (fun he => ?_)
    apply hp
    rw [he]
    exact hb
  · unfold ResistsD4
    intro c hsize hbud hsup hwidth
    obtain ⟨G, rest, hceq, hrestsize⟩ := d4_decomp c s hsize
    subst hceq
    rcases defeats4_or_witness4 cert (Ac0D4.mk (G :: rest.gates)) with hcor | ⟨a, ha, hne⟩
    · refine ⟨p, by simp, ?_⟩
      exact hF G rest hrestsize ⟨hrestsize, hcor⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-! ### 9. THE SELD4 PACKAGING AND THE CONDITIONAL CLOSURE -/

/-- **THE D4 SELECTION HYPOTHESIS (the conditional closure's load):** the
∀-closure of the step's remaining obligation, verbatim mirroring `B5F.SelAC0`
at the D4 measure. For every rung `s`, every inner budget `b`, every support
bound `w`, every width `n`, and every certificate `cert` carrying the D4
invariant, exhibit the entering point p with (i) `p ∉ cert`, (ii)
`p.length = n`, and (iii) p misclassifies EVERY D4 (F4)-pair. A named
HYPOTHESIS, never discharged by construction; the discharge is census-gated
and open (the depth-4 census does not exist yet). -/
def SelD4 : Prop :=
  ∀ (s b w n : Nat) (cert : List (List Bool)), CertInvD4 s b w n cert →
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
        defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p

/-- The packaging pin: `SelD4` is EXACTLY the ∀-closure of the selection
obligation over all `(cert, s, b, w, n)` instances — no more, no less. -/
theorem selD4_iff_closure :
    SelD4 ↔ ∀ (cert : List (List Bool)) (s b w n : Nat), CertInvD4 s b w n cert →
      ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
        ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
          defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p := by
  constructor
  · intro hsel cert s b w n hcert
    exact hsel s b w n cert hcert
  · intro hall s b w n cert hcert
    exact hall cert s b w n hcert

/-- The one-instance elimination: `SelD4` at the instance `(cert, s, b, w, n)`
IS the selection obligation for that instance. -/
theorem selD4_elim (hsel : SelD4) (s b w n : Nat) (cert : List (List Bool))
    (hcert : CertInvD4 s b w n cert) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (G : D4Gate) (rest : Ac0D4), d4Size rest = s →
        defPairF4 cert s G rest → evalD4 (pairD4 G rest) p ≠ satOfBits p :=
  hsel s b w n cert hcert

/-! #### The D4 bases (no new receipt needed — see §C of the header) -/

/-- **RUNG ZERO of the D4 track (PROVEN):** A5 (w = 1, n = 8, budget b = 0)
carries the D4 invariant at rung 0 — the only d4Size-0 circuit is the empty
OR (constant false), and A5's ON point errs on it. -/
theorem trackInvD4_zero : TrackInvD4 0 := by
  refine ⟨0, 1, 8, A5, a5_uniform, B5F.mutuallySep_A5, ?_⟩
  intro c hsize hbud hsup hwidth
  cases c with
  | mk gs =>
    have hgs : gs = [] := by
      cases gs with
      | nil => rfl
      | cons x xs =>
        simp only [d4Size_mk, List.length_cons] at hsize
        omega
    subst hgs
    refine ⟨false :: true :: List.replicate 6 false, a5_a_mem, ?_⟩
    show (false : Bool) ≠ satOfBits (false :: true :: List.replicate 6 false)
    rw [a5_head_on]
    exact fun h => Bool.noConfusion h

/-- **RUNG ONE of the D4 track (PROVEN, from the BANKED consumption THROUGH
THE CONTAINMENT):** A5 resists every 1-gate D4 circuit on the support-1
full-width fragment at width 8, for the banked budget corner b = 0 — via
`resistsD4_of_resistsRich` on BridgeAc0R's banked `a5_rich_resists`. THE
D4 BASE'S HONEST STATUS: banked HERE, no new receipt and no new census
needed — the S2 base transports through the containment (§C of the header;
the transport is budget-free, so ANY b is available at this rung from the
same S2 receipt; the b = 0 corner is the banked instantiation the closure
consumes). -/
theorem trackInvD4_one : TrackInvD4 1 :=
  ⟨0, 1, 8, A5, a5_uniform, B5F.mutuallySep_A5,
    resistsD4_of_resistsRich A5 1 0 1 8 a5_rich_resists⟩

/-! #### THE CONDITIONAL CLOSURES (PROVEN, zero sorries) -/

/-- **THE CONDITIONAL CLOSURE (PROVEN, `trackInvAC0_all_conditional`'s D4
mirror):** given the selection hypothesis `SelD4`, the D4 invariant holds at
EVERY rung. By induction on s (from the banked base `trackInvD4_zero`): the
step takes the certificate from the induction hypothesis, `SelD4` at that
instance produces the entering point p, and `certInvD4_extend` concludes
rung s + 1. One line per step. Nothing here discharges `SelD4` (the depth-4
census gate is open; the discharge remains open). -/
theorem trackInvD4_all_conditional (hsel : SelD4) : ∀ s : Nat, TrackInvD4 s := by
  intro s
  induction s with
  | zero => exact trackInvD4_zero
  | succ s ih =>
    obtain ⟨b, w, n, cert, hcert⟩ := ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s b w n cert hcert
    exact ⟨b, w, n, cert ++ [p], certInvD4_extend cert s b w n p hcert hp hplen hF⟩

/-- **THE FROM-ONE VARIANT (PROVEN):** the same closure with the induction
started at the banked base `trackInvD4_one` (A5 at rung 1, through the
containment) — the 0-case is not needed here. -/
theorem trackInvD4_all_from_one_conditional (hsel : SelD4) :
    ∀ s : Nat, 1 ≤ s → TrackInvD4 s := by
  have step : ∀ s : Nat, TrackInvD4 s → TrackInvD4 (s + 1) := by
    intro s ih
    obtain ⟨b, w, n, cert, hcert⟩ := ih
    obtain ⟨p, hp, hplen, hF⟩ := hsel s b w n cert hcert
    exact ⟨b, w, n, cert ++ [p], certInvD4_extend cert s b w n p hcert hp hplen hF⟩
  intro s hs
  induction s with
  | zero => exact absurd hs (by omega)
  | succ s ih =>
    cases s with
    | zero => exact trackInvD4_one
    | succ s' => exact step (s' + 1) (ih (by omega))

/-! ### 10. THE HONESTY LEDGER (what closed, what is named, what the
instrument generates) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the projection machinery (`projIn`, `projIn_getD`, `projIn_congr`,
  `projRow`, `projIn_eq_projRow` — the projection IS the truth-table row
  reading) and the two-layer transfer engine `evalD4_congr_head` (the per-gate
  half `d4GateEval_congr` composed THROUGH the banked S2 engine
  `evalRich_congr_head`; the OR half `evalGatesD4_congr`);
- the D4 encoding (`D4Gate` with the structural completeness `hinner`,
  `Ac0D4`, `evalD4`), the measures (`d4Size` = the gate count pinned exactly,
  `d4InnerBudget` = the per-gate composition cap as a separate fragment,
  `d4SupportW`, `d4Width`), the pair circuit and the exact decomposition
  `d4_decomp`;
- the mirror/containment datum (`mirrorGate`, `d4GateEval_eq_midEvalR`,
  `evalD4_eq_evalRich_mirror`, `resistsD4_of_resistsRich`): at the
  gate-count measure the depth-4 class is functionally contained in the S2
  class at the same (s, w), ANY inner budget — the composition's first extra
  layer is PRICED, not class-widening, at this pricing (the honest §2(c)
  reading of the pricing text); the genuinely new S3 content is the sharing
  (S3-D2) and the composed-size measure (named, open);
- the D4 errs-set with both membership directions plus the nonemptiness on a
  resisting certificate, the defeats notions and the constructive dichotomy;
- the condition-F biconditional's D4 form: forward unconditional, backward
  conditional on the two glosses, and the exact combined iff — the D4 form
  closes exactly as far as the S0/S2 forms close; the glosses' discharge is
  NOT claimed (census-gated, open);
- the placement condition's composition bridge and the escape exhibit BY
  EXACT LIFT (`escapeGateD4_eval`: the depth-3 escape gate's function,
  verbatim; `escapeGateD4_reads_past_tip`: the dodge still excludes a REAL
  gate — not a depth-4 census row);
- the misclassification transfer and both data-matched wrappers;
- the step `certInvD4_extend` (closed, conditional on exactly the selection
  load `hF`; decomposition: ONE HEAD D4-GATE + AN EXACTLY-s-GATE REST via
  `d4_decomp`; the budget b carried through unchanged);
- the packaging and both conditional closures from the D4 bases
  (`trackInvD4_zero` direct; `trackInvD4_one` THROUGH the containment — the
  D4 base's resistance IS banked here, no new receipt needed).

**WHAT IS NAMED, NOT PROVEN (the census-gated carries):**
- `SelD4`'s discharge — the selection obligation at D4 is open, exactly as
  `B5D.SelC`'s is at S0 and `B5F.SelAC0`'s is at S2;
- the two glosses' discharge for the actual cover gates;
- THE PLACEMENT EVOLUTION (the datum this instrument generates, §F of the
  header): the depth-4 escape shape AWAITS THE DEPTH-4 CENSUS. The
  falsifier-forward note, stated never claimed: a depth-4 cover gate reading
  wires ≥ 2k at a sampled k where NO k survives the dodge kills the
  placement hypothesis outright (a banked negative when found), alongside the
  H-TRANS-at-depth-4 falsifier of the pricing's §2(a). The plan: at each
  sampled (n, s, k), census the depth-4 cover gates' outer supports
  (`d4GateMaxWire`), compare against 2k, record whether the escape is
  realized at depth 4 — the evolution rows consumed by S3-D2 (the sharing).

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
schema, measure, predicate and datum above is a FILTER on the receipts and
the rows, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

end B5G
