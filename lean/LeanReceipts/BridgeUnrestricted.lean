import LeanReceipts.Statement
import LeanReceipts.Bridge
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import Mathlib.Tactic

/-!
# B6 / BR3-c-α — THE WIDTH-UNRESTRICTED ATTACKING SIDE

The bridge's third rung, increment α (per
`record/data/bridge_br3cd_pricing_paper_form.md` §2(a), the pricing's
RECOMMENDED FIRST increment: the cheapest honest rung, no new receipt
required, every lemma an eval identity or finite bookkeeping, arm-free).
It stands entirely on BR3-b's bank (`BridgeAc0R.lean`: `MidRich`, the
`patIdx` machinery, `flattenRich` + its eval identity + the s·2^w bound,
`resistsRich_of_resistsC`) and BR3-a's (`BridgeAc0.lean`: `Ac0Circ3`,
`midEval`/`termGates`, `junkGate`, `embedDNF`), plus BR2's junk reading
(`Bridge.lean`: `termGates_eq_termSat_drop`, `attack_junk_alive`,
`resistsC_onPoint`).

§1. THE RICH-SIDE NORMALIZATION. `normalizeRich n g` restricts a rich
middle gate to the width-n fragment: the live support `wires' =
g.wires.filter (< n)`, and the table pinned at the JUNK-ZERO rows: the
row `normRow ws n r'` = the full-support row whose live bits are `r'`'s
bits and whose DROPPED (≥ n) bits are all `false`. THE EVAL SEMANTICS OF
THE JUNK (resolved from `patIdx`'s actual behavior, not from intent): on
a width-n input, `patIdx ws a` reads `a.getD w false` on every wire, and
`a.getD w false = false` for every wire `w ≥ n` (`getD_offlen`), so the
rows a width-n input can reach are EXACTLY the junk-zero rows — one per
live pattern. Hence pinning the table at the junk-zero rows is the
HONEST restriction and the eval identity
`normalizeRich_eval : midEvalR g a = midEvalR (normalizeRich n g) a`
holds for EVERY width-n input.

**THE PRICING'S OR-EXTENSION, RESOLVED.** The pricing §2(a) prices the
non-junk-consistent case as "the OR-extension over the dropped-bit
variants". THAT FORM IS NOT THE HONEST ONE: on width-n inputs the
dropped wires' bits are CONSTANTLY `false`, so a row with a junk bit =
1 is UNREACHABLE there, and ORing its value in would change the gate's
behavior on width-n inputs (falsifier-shaped: a gate `wires = [0, 10]`,
`tt = [false, true, false, false]`, n = 8 evaluates CONSTANT-FALSE on
every width-8 input — wire 10 always reads `false` — while the
OR-extension over the dropped-bit variants would normalize it to
constant-TRUE, breaking the eval identity). The honest normalization is
the junk-ZERO pinning, and `junkConsistent n g` (every two rows
agreeing on the live wires have equal table values) is exactly the
condition under which the pricing's two descriptions COINCIDE:
`orExtendVal_eq_pinned` proves junk-consistent ⇒ OR-extension =
junk-zero pinning. When junk-consistency fails, the junk-zero pinning
is the form whose eval identity holds — this session banks the
identity-compatible form and records the discrepancy openly.

**THE CONSTANT-GATE CRUX, RESOLVED.** A fully-junk gate (every wire
≥ n) normalizes to a CONSTANT gate: `wires = []`, constant
`g.tt.getD 0 false` (`junk_gate_normalized`). If the constant is FALSE
the gate is inert on width-n inputs (`junk_gate_harmless`); if TRUE it
fires EVERYWHERE (`junk_const_true_fires`). A constant-TRUE gate errs
on every OFF-labeled point, so it does NOT defeat resistance — it only
forces the certificate to carry an OFF point, and `resistsC_offPoint`
proves `B5C.ResistsC cert (s·2^w)` at `s ≥ 1` forces exactly that (the
all-any full-width term fires everywhere, so an all-ON certificate
cannot resist). THE CRUX CLOSES CLEANLY: no class discipline is
needed, the junk decision "handle in the transport" survives verbatim,
and the unrestricted resistance is stated over the FULL class with NO
exclusion. (The brief's worry — "a constant-TRUE circuit errs nowhere"
— is true only of ALL-ON certificates, which no resisting `ResistsC`
certificate is.)

§2. THE UNRESTRICTED TRANSPORT (closing RR2). `ResistsRichUnrestricted
cert s w` = every rich circuit of richSize `s` with support ≤ `w` —
READING ANY WIRES WHATSOEVER, no `richWidth n` side condition — errs on
some certificate point. `resistsRich_unrestricted`: `B5C.ResistsC cert
(s·2^w)` implies it (uniform cert). The route: normalize (the eval
identity `evalRich_agree_on_points` holds ON THE CERT POINTS, the only
points the resistance clause quantifies over), then the normalized
circuit is full-width (`normalizeRich_richWidth`) at the same richSize
(`normalizeRich_size`) and support ≤ w (`normalizeRich_supportW`), so
BR3-b's flattening + padding argument fires verbatim. The banked
consumptions re-state width-free (§5).

§3. THE AC0CIRC3 DICHOTOMY (BR3-a's R3/R4, the prefix side). On a
width-n input a middle gate `t` reads wire `j` as `a.getD j false`; for
`j ≥ n` that is `false`, so a `Lit.one` literal past position n KILLS
the AND (the gate is constant-false there), while `Lit.zero`/`Lit.any`
literals past position n are SATISFIED/INERT. `normGate n t` = the
honest typed normalization: if `t.drop n` contains a `Lit.one`, the
wire-inert junk gate `junkGate n` (constant-false on width-n inputs in
the wire reading AND typed-inert — the junk the transports filter);
otherwise the full-width term `t.take n ++ replicate (n - |t.take n|)
any` (short gates EXTEND by inert `any` — the `attack_junk_alive`
exhibit is a SHORT gate, and its wire reading firing is honest). The
per-gate identity `normGate_eval : midEval t a = termSat (normGate n t)
a` for every width-n input pins where the two readings differ, and
`Ac0Circ3_gate_dichotomy` states it in the pricing's full-width-or-junk
form: a gate is either constant-false on width-n (out-of-range `one`)
or ≡ a full-width term.

§4. THE TRANSPORTS. `err_embedDNF_of_resistsC_unrestricted` closes R3
(the unrestricted embedding transport: no width side condition on the
attacking terms — the junk gates are handled IN the transport, they are
just data `ResistsC` already quantifies over).
`resistsAC0m1_of_resistsCirc` closes R4's M1 direction (typed circuit
resistance ⇒ wire reading resistance, uniform certs);
`resistsAC0size_of_resistsC` / `resistsAC0size_of_resistsCirc` and
`resistsC_of_resistsAC0size` close R4's gate-count direction in both
directions. The banked rich consumptions re-state width-free (§5).

SCOPE: BR3-c-α banks NO new receipt, NO new (s, w) corner, NO new
resistance anywhere (the same banked fan-in bounds, now width-free);
every lemma is an eval identity or finite bookkeeping, arm-free
throughout (no LP anywhere). Every definition is a FILTER on the
receipts, never a claim about SAT or circuits. There is NO P = NP claim
and NO P != NP claim of any kind here or downstream. A rung that fails
is a banked negative.
-/

set_option maxHeartbeats 100000000

deriving instance DecidableEq for Lit

/-! ### 0. Small list helpers (the bookkeeping the identities consume) -/

/-- `(l.map f).any p = l.any (fun x => p (f x))` — the any-through-map
congruence. -/
theorem list_any_map {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.map f).any p = l.any (fun x => p (f x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.any_cons, ih]

/-- The any-through-pointwise congruence. -/
theorem list_any_congr {α : Type} (f g : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, f x = g x) → l.any f = l.any g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    show (f x || xs.any f) = (g x || xs.any g)
    rw [h x (by simp), ih (fun y hy => h y (by rw [List.mem_cons]; exact Or.inr hy))]

/-- A Bool equality from a `= true` iff. -/
theorem bool_eq_of_true_iff {x y : Bool} (h : (x = true ↔ y = true)) : x = y := by
  cases x <;> cases y <;> simp_all

/-- `getD` through a map, in bounds (the total reader `atIdx`'s `getD`
analogue). -/
theorem getD_map_at : ∀ (l : List Nat) (f : Nat → Bool) (j : Nat), j < l.length →
    (l.map f).getD j false = f (atIdx l j) := by
  intro l
  induction l with
  | nil => intro f j hj; simp at hj
  | cons x xs ih =>
    intro f j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show (xs.map f).getD j' false = f (atIdx xs j')
      exact ih f j' (by simp only [List.length_cons] at hj; omega)

/-- The total reader into a replicate, in bounds: the replicated value. -/
theorem atIdx_replicate [Inhabited α] : ∀ (k : Nat) (x : α) (j : Nat), j < k →
    atIdx (List.replicate k x) j = x := by
  intro k
  induction k with
  | zero => intro x j hj; simp at hj
  | succ k ih =>
    intro x j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show atIdx (List.replicate k x) j' = x
      exact ih x j' (by omega)

/-- The total reader into a `take` agrees with the original list. -/
theorem atIdx_take : ∀ (t : List Lit) (n j : Nat), j < (t.take n).length →
    atIdx (t.take n) j = atIdx t j := by
  intro t
  induction t with
  | nil =>
    intro n j hj
    have h0 : ([] : List Lit).take n = [] := by cases n <;> rfl
    rw [h0] at hj
    simp at hj
  | cons x xs ih =>
    intro n j hj
    cases n with
    | zero => simp at hj
    | succ m =>
      cases j with
      | zero => rfl
      | succ j' =>
        show atIdx (xs.take m) j' = atIdx xs j'
        have hj' : j' < (xs.take m).length := by
          rw [List.length_take] at hj
          rw [List.length_take]
          simp only [List.length_cons] at hj
          omega
        exact ih m j' hj'

/-- `filter` preserves `Nodup` (stated here because the banked files
avoid the Mathlib name; the proof is the plain induction). -/
theorem nodup_filter_aux : ∀ (ws : List Nat) (p : Nat → Bool), ws.Nodup →
    (ws.filter p).Nodup := by
  intro ws p
  induction ws with
  | nil => intro _; exact List.nodup_nil
  | cons w ws ih =>
    intro h
    obtain ⟨hnot, hnod⟩ := List.nodup_cons.mp h
    cases hw : p w with
    | false =>
      have hf : (w :: ws).filter p = ws.filter p := by
        simp only [List.filter, hw]
      rw [hf]
      exact ih hnod
    | true =>
      have hf : (w :: ws).filter p = w :: ws.filter p := by
        simp only [List.filter, hw]
      rw [hf]
      refine List.nodup_cons.mpr ⟨fun hm => hnot ?_, ih hnod⟩
      exact List.mem_of_mem_filter hm

/-! ### 1. THE RICH-SIDE NORMALIZATION: `normRow`, `normalizeRich`,
the eval identity, the bookkeeping -/

/-- **THE JUNK-ZERO ROW**: the full-support row index whose bit at the
position of every dropped (≥ n) wire is `false` and whose live bits are
`r'`'s bits (MSB-first over the live order — the same order
`patIdx` reads). -/
def normRow : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: ws, n, r' =>
      (if w < n then (r' / 2 ^ (ws.filter (fun i => i < n)).length) % 2 else 0)
          * 2 ^ ws.length
        + normRow ws n (r' % 2 ^ (ws.filter (fun i => i < n)).length)

theorem normRow_nil (n r' : Nat) : normRow [] n r' = 0 := rfl

theorem normRow_cons (w : Nat) (ws : List Nat) (n r' : Nat) :
    normRow (w :: ws) n r' =
      (if w < n then (r' / 2 ^ (ws.filter (fun i => i < n)).length) % 2 else 0)
          * 2 ^ ws.length
        + normRow ws n (r' % 2 ^ (ws.filter (fun i => i < n)).length) := rfl

/-- The junk-zero row is a genuine row: bounded by `2 ^ |wires|`. -/
theorem normRow_lt : ∀ (ws : List Nat) (n r' : Nat),
    r' < 2 ^ (ws.filter (fun i => i < n)).length → normRow ws n r' < 2 ^ ws.length := by
  intro ws
  induction ws with
  | nil => intro n r' _; simp [normRow_nil]
  | cons w ws ih =>
    intro n r' hr'
    by_cases hw : w < n
    · have hf : (w :: ws).filter (fun i => i < n) = w :: ws.filter (fun i => i < n) := by
        simp [List.filter, hw]
      rw [hf, List.length_cons] at hr'
      have hih := ih n (r' % 2 ^ (ws.filter (fun i => i < n)).length)
        (Nat.mod_lt r' (Nat.two_pow_pos _))
      rw [normRow_cons, if_pos hw]
      have h1 : (r' / 2 ^ (ws.filter (fun i => i < n)).length) % 2 ≤ 1 :=
        Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      have hprod : (r' / 2 ^ (ws.filter (fun i => i < n)).length) % 2 * 2 ^ ws.length
          ≤ 2 ^ ws.length := by
        rcases Nat.mod_two_eq_zero_or_one
          (r' / 2 ^ (ws.filter (fun i => i < n)).length) with h0 | h1'
        · rw [h0]; simp
        · rw [h1']; simp
      have hpow : 2 ^ (ws.length + 1) = 2 ^ ws.length + 2 ^ ws.length := by
        rw [Nat.pow_succ]; ring
      rw [show (w :: ws).length = ws.length + 1 from rfl, hpow]
      omega
    · have hf : (w :: ws).filter (fun i => i < n) = ws.filter (fun i => i < n) := by
        simp [List.filter, hw]
      rw [hf] at hr'
      rw [normRow_cons, if_neg hw, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hr']
      refine Nat.lt_of_lt_of_le (ih n r' hr') ?_
      rw [show (w :: ws).length = ws.length + 1 from rfl]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

/-- A gate reading only wires ≥ n evaluates its pattern index to zero
on width-n inputs (every read wire is past the end, `false`). -/
theorem patIdx_all_ge_zero (a : List Bool) (n : Nat) (ha : a.length = n) :
    ∀ ws : List Nat, (∀ i ∈ ws, n ≤ i) → patIdx ws a = 0 := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro h
    have hw : n ≤ w := h w (by simp)
    show (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a = 0
    have hbit : a.getD w false = false := getD_offlen a w (by rw [ha]; omega)
    rw [hbit]
    show (0 : Nat) * 2 ^ ws.length + patIdx ws a = 0
    rw [Nat.zero_mul, Nat.zero_add, ih (fun i hi => h i (by simp [hi]))]

/-- **THE ROW CORRESPONDENCE (the eval identity's core)**: on a
width-n input the pattern index over the FULL support IS the junk-zero
row of the pattern index over the live support — the dropped wires'
bits are `a.getD w false = false` (`getD_offlen`), pinned at zero. -/
theorem patIdx_normRow : ∀ (ws : List Nat) (n : Nat) (a : List Bool), a.length = n →
    patIdx ws a = normRow ws n (patIdx (ws.filter (fun i => i < n)) a) := by
  intro ws
  induction ws with
  | nil => intro n a _; rfl
  | cons w ws ih =>
    intro n a ha
    have hlt : patIdx (ws.filter (fun i => i < n)) a
        < 2 ^ (ws.filter (fun i => i < n)).length := patIdx_lt _ a
    by_cases hw : w < n
    · have hf : (w :: ws).filter (fun i => i < n) = w :: ws.filter (fun i => i < n) := by
        simp [List.filter, hw]
      rw [hf, normRow_cons, if_pos hw]
      cases hb : a.getD w false with
      | false =>
        have hp : patIdx (w :: ws.filter (fun i => i < n)) a
            = patIdx (ws.filter (fun i => i < n)) a := by
          show (if a.getD w false then 1 else 0)
              * 2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a = _
          rw [hb]; simp
        rw [hp, Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.zero_mul,
          Nat.mod_eq_of_lt hlt, Nat.zero_add]
        show (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a
            = normRow ws n (patIdx (ws.filter (fun i => i < n)) a)
        rw [hb]
        show 0 * 2 ^ ws.length + patIdx ws a
            = normRow ws n (patIdx (ws.filter (fun i => i < n)) a)
        rw [Nat.zero_mul, Nat.zero_add, ih n a ha]
      | true =>
        have hp : patIdx (w :: ws.filter (fun i => i < n)) a
            = 2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a := by
          show (if a.getD w false then 1 else 0)
              * 2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a = _
          rw [hb]; simp
        rw [hp]
        have hd : (2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a)
            / 2 ^ (ws.filter (fun i => i < n)).length = 1 := by
          have h1 : 2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a
              = patIdx (ws.filter (fun i => i < n)) a
                + 1 * 2 ^ (ws.filter (fun i => i < n)).length := by
            rw [Nat.add_comm, Nat.one_mul]
          rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hmodr : (2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a)
            % 2 ^ (ws.filter (fun i => i < n)).length
            = patIdx (ws.filter (fun i => i < n)) a := by
          have h1 : 2 ^ (ws.filter (fun i => i < n)).length
              + patIdx (ws.filter (fun i => i < n)) a
              = patIdx (ws.filter (fun i => i < n)) a
                + 1 * 2 ^ (ws.filter (fun i => i < n)).length := by
            rw [Nat.add_comm, Nat.one_mul]
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        have hone : 1 % 2 = 1 := by decide
        rw [hd, hone, hmodr]
        show (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a
            = 1 * 2 ^ ws.length + normRow ws n (patIdx (ws.filter (fun i => i < n)) a)
        rw [hb, ih n a ha]
        rfl
    · have hf : (w :: ws).filter (fun i => i < n) = ws.filter (fun i => i < n) := by
        simp [List.filter, hw]
      rw [hf, normRow_cons, if_neg hw, Nat.zero_mul, Nat.zero_add,
        Nat.mod_eq_of_lt hlt]
      have hge : n ≤ w := by omega
      have hbit : a.getD w false = false := getD_offlen a w (by rw [ha]; omega)
      show (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a
          = normRow ws n (patIdx (ws.filter (fun i => i < n)) a)
      rw [hbit]
      show 0 * 2 ^ ws.length + patIdx ws a
          = normRow ws n (patIdx (ws.filter (fun i => i < n)) a)
      rw [Nat.zero_mul, Nat.zero_add, ih n a ha]

/-- **THE RESTRICTION** (the pricing's `normalizeRich n g`): the live
support `wires' = g.wires.filter (< n)` (the order kept, Nodup
preserved); the table pinned at the junk-zero rows — for each live row
pattern `r'`, the original table's value at THE row a width-n input can
reach (junk bits `false`). This is the identity-compatible honest
restriction; see the header for the OR-extension resolution. -/
def normalizeRich (n : Nat) (g : MidRich) : MidRich :=
  { wires := g.wires.filter (fun i => i < n)
    tt := (List.range (2 ^ (g.wires.filter (fun i => i < n)).length)).map
            (fun r' => g.tt.getD (normRow g.wires n r') false)
    hlen := by simp
    hnodup := nodup_filter_aux g.wires (fun i => i < n) g.hnodup }

theorem normalizeRich_wires (n : Nat) (g : MidRich) :
    (normalizeRich n g).wires = g.wires.filter (fun i => i < n) := rfl

theorem normalizeRich_tt (n : Nat) (g : MidRich) :
    (normalizeRich n g).tt =
      (List.range (2 ^ (g.wires.filter (fun i => i < n)).length)).map
        (fun r' => g.tt.getD (normRow g.wires n r') false) := rfl

/-- The normalized table reads the original at the junk-zero row. -/
theorem normalizeRich_tt_getD (n : Nat) (g : MidRich) (r' : Nat)
    (hr' : r' < 2 ^ (g.wires.filter (fun i => i < n)).length) :
    (normalizeRich n g).tt.getD r' false = g.tt.getD (normRow g.wires n r') false := by
  rw [normalizeRich_tt,
    getD_map_at (List.range (2 ^ (g.wires.filter (fun i => i < n)).length))
      (fun r => g.tt.getD (normRow g.wires n r) false) r'
      (by rw [List.length_range]; exact hr'),
    atIdx_range (2 ^ (g.wires.filter (fun i => i < n)).length) r' hr']

/-- **THE EVAL IDENTITY (deliverable 1)**: the restriction preserves
the gate's value on EVERY width-n input — the row correspondence
`patIdx_normRow` (the junk bits pinned false are exactly what `patIdx`
reads there). -/
theorem normalizeRich_eval (n : Nat) (g : MidRich) (a : List Bool) (ha : a.length = n) :
    midEvalR g a = midEvalR (normalizeRich n g) a := by
  show g.tt.getD (patIdx g.wires a) false
      = (normalizeRich n g).tt.getD (patIdx (normalizeRich n g).wires a) false
  rw [normalizeRich_wires, normalizeRich_tt,
    getD_map_at _ _ _ (by rw [List.length_range]; exact patIdx_lt _ a),
    atIdx_range _ _ (patIdx_lt _ a),
    patIdx_normRow g.wires n a ha]

/-- The junk consistency condition, as the pricing defines it: every
two rows agreeing on the live wires have equal table values. -/
def junkConsistent (n : Nat) (g : MidRich) : Prop :=
  ∀ (r s : Nat), r < 2 ^ g.wires.length → s < 2 ^ g.wires.length →
    (∀ j : Nat, j < g.wires.length → atIdx g.wires j < n →
      rowBit g.wires.length r j = rowBit g.wires.length s j) →
    g.tt.getD r false = g.tt.getD s false

/-- The projecting-row predicate as a Bool: row `r` agrees with the
junk-zero row of `r'` on every LIVE wire. -/
def projBits (ws : List Nat) (n r' r : Nat) : Bool :=
  (List.range ws.length).all (fun j =>
    if atIdx ws j < n then
      decide (rowBit ws.length r j = rowBit ws.length (normRow ws n r') j)
    else true)

theorem projBits_iff (ws : List Nat) (n r' r : Nat) : projBits ws n r' r = true ↔
    ∀ j : Nat, j < ws.length → atIdx ws j < n →
      rowBit ws.length r j = rowBit ws.length (normRow ws n r') j := by
  constructor
  · intro h j hj hw
    have hall : (List.range ws.length).all (fun j =>
        if atIdx ws j < n then
          decide (rowBit ws.length r j = rowBit ws.length (normRow ws n r') j)
        else true) = true := h
    have hall' := (List.all_eq_true.mp hall) j (List.mem_range.mpr hj)
    rw [if_pos hw] at hall'
    exact of_decide_eq_true hall'
  · intro h
    show (List.range ws.length).all (fun j =>
      if atIdx ws j < n then
        decide (rowBit ws.length r j = rowBit ws.length (normRow ws n r') j)
      else true) = true
    refine List.all_eq_true.mpr (fun j hj => ?_)
    rw [List.mem_range] at hj
    by_cases hw : atIdx ws j < n
    · rw [if_pos hw]
      exact decide_eq_true_iff.mpr (h j hj hw)
    · rw [if_neg hw]

theorem projBits_normRow (ws : List Nat) (n r' : Nat) :
    projBits ws n r' (normRow ws n r') = true :=
  (projBits_iff ws n r' _).mpr (fun _ _ _ => rfl)

theorem normRow_mem_projecting (ws : List Nat) (n r' : Nat)
    (hr' : r' < 2 ^ (ws.filter (fun i => i < n)).length) :
    normRow ws n r' ∈ (List.range (2 ^ ws.length)).filter (projBits ws n r') :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (normRow_lt ws n r' hr'),
    projBits_normRow ws n r'⟩

/-- **THE PRICING'S OR-EXTENSION**: the OR over all rows projecting to
`r'` (agreeing with the junk-zero row on the live wires). -/
def orExtendVal (g : MidRich) (n : Nat) (r' : Nat) : Bool :=
  ((List.range (2 ^ g.wires.length)).filter (projBits g.wires n r')).any
    (fun r => g.tt.getD r false)

/-- **THE TWO DESCRIPTIONS COINCIDE EXACTLY WHEN JUNK-CONSISTENT:**
under `junkConsistent n g`, the OR-extension's value at `r'` is the
junk-zero pinning — every projecting row has the same table value. When
junk-consistency FAILS, the OR-extension differs from the pinning, and
the pinning is the form whose eval identity holds (see the header). -/
theorem orExtendVal_eq_pinned (n : Nat) (g : MidRich) (hc : junkConsistent n g)
    (r' : Nat) (hr' : r' < 2 ^ (g.wires.filter (fun i => i < n)).length) :
    orExtendVal g n r' = g.tt.getD (normRow g.wires n r') false := by
  have hnorm_lt : normRow g.wires n r' < 2 ^ g.wires.length :=
    normRow_lt g.wires n r' hr'
  have hmem : normRow g.wires n r'
      ∈ (List.range (2 ^ g.wires.length)).filter (projBits g.wires n r') :=
    normRow_mem_projecting g.wires n r' hr'
  unfold orExtendVal
  cases hv : g.tt.getD (normRow g.wires n r') false with
  | false =>
    rw [List.any_eq_false]
    intro r hr
    obtain ⟨hrange, hproj⟩ := List.mem_filter.mp hr
    have hb : r < 2 ^ g.wires.length := List.mem_range.mp hrange
    have hag := (projBits_iff g.wires n r' r).mp hproj
    have hval := hc r (normRow g.wires n r') hb hnorm_lt hag
    show ¬(g.tt.getD r false = true)
    rw [hval, hv]
    simp
  | true =>
    rw [List.any_eq_true]
    exact ⟨normRow g.wires n r', hmem, hv⟩

/-! #### The circuit-level normalization (deliverable 2) -/

/-- **THE CIRCUIT-LEVEL NORMALIZATION** (per gate). -/
def normalizeRich_circuit (n : Nat) (c : Ac0Rich) : Ac0Rich :=
  Ac0Rich.mk (c.gates.map (normalizeRich n))

/-- **THE CIRCUIT-LEVEL EVAL IDENTITY**: the circuit and its
normalization agree on EVERY width-n input. -/
theorem normalizeRich_circuit_eval (n : Nat) (c : Ac0Rich) (a : List Bool)
    (ha : a.length = n) :
    evalRich c a = evalRich (normalizeRich_circuit n c) a := by
  show c.gates.any (fun g => midEvalR g a)
      = (c.gates.map (normalizeRich n)).any (fun g => midEvalR g a)
  rw [list_any_map (normalizeRich n) (fun g => midEvalR g a) c.gates]
  exact list_any_congr _ _ c.gates (fun g _ => normalizeRich_eval n g a ha)

/-- The agreement ON THE CERT POINTS — the form the unrestricted
transport consumes (the only points the resistance clause quantifies
over). -/
theorem evalRich_agree_on_points (n : Nat) (cert : List (List Bool)) (c : Ac0Rich)
    (hunif : ∀ a ∈ cert, a.length = n) :
    ∀ a ∈ cert, evalRich c a = evalRich (normalizeRich_circuit n c) a :=
  fun a ha => normalizeRich_circuit_eval n c a (hunif a ha)

/-- **THE SUPPORT DOES NOT GROW**: the normalization's wire count is at
most the original's (a filter only drops). -/
theorem normalizeRich_wires_length_le (n : Nat) (g : MidRich) :
    (normalizeRich n g).wires.length ≤ g.wires.length :=
  List.length_filter_le _ _

/-- The support-w fragment transports: `|wires|` only shrinks. -/
theorem normalizeRich_supportW (n : Nat) (c : Ac0Rich) (w : Nat)
    (h : richSupportW c w) : richSupportW (normalizeRich_circuit n c) w := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
  show (normalizeRich n g0).wires.length ≤ w
  rw [normalizeRich_wires]
  exact Nat.le_trans (List.length_filter_le _ _) (h g0 hg0)

/-- **THE SIZE IS UNCHANGED**: richSize is the gate count, and the
per-gate map preserves the list length. -/
theorem normalizeRich_size (n : Nat) (c : Ac0Rich) :
    richSize (normalizeRich_circuit n c) = richSize c := by
  show (c.gates.map (normalizeRich n)).length = c.gates.length
  rw [List.length_map]

/-- **THE NORMALIZED CIRCUIT IS FULL-WIDTH** — the side condition BR3-b's
flattening needs, now automatic. -/
theorem normalizeRich_richWidth (n : Nat) (c : Ac0Rich) :
    richWidth n (normalizeRich_circuit n c) := by
  intro g hg i hi
  obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
  rw [normalizeRich_wires] at hi
  have h2 := List.mem_filter.mp hi
  exact of_decide_eq_true h2.2

/-! #### The constant-gate crux (deliverable 5): resolved from patIdx -/

/-- **A FULLY-JUNK GATE NORMALIZES TO A CONSTANT**: if every wire of
`g` is ≥ n, the live support is empty (a constant gate, `tt.length =
1`), and its constant is `g.tt.getD 0 false` — the original table's
value at the all-junk-bits-zero row, which is the only row a width-n
input can reach (`patIdx` reads `false` on every wire ≥ n). -/
theorem junk_gate_normalized (n : Nat) (g : MidRich) (hjunk : ∀ i ∈ g.wires, n ≤ i)
    (a : List Bool) (ha : a.length = n) :
    (normalizeRich n g).wires = [] ∧
      midEvalR (normalizeRich n g) a = g.tt.getD 0 false := by
  refine ⟨?_, ?_⟩
  · rw [normalizeRich_wires]
    refine List.filter_eq_nil_iff.mpr (fun i hi hdec => ?_)
    exact absurd (of_decide_eq_true hdec) (Nat.not_lt.mpr (hjunk i hi))
  · rw [← normalizeRich_eval n g a ha]
    show g.tt.getD (patIdx g.wires a) false = g.tt.getD 0 false
    rw [patIdx_all_ge_zero a n ha g.wires hjunk]

/-- The constant-FALSE junk gate: inert on every width-n input. -/
theorem junk_gate_harmless (n : Nat) (g : MidRich) (hjunk : ∀ i ∈ g.wires, n ≤ i)
    (hfalse : g.tt.getD 0 false = false) (a : List Bool) (ha : a.length = n) :
    midEvalR (normalizeRich n g) a = false := by
  have h := junk_gate_normalized n g hjunk a ha
  rw [h.2, hfalse]

/-- The constant-TRUE junk gate: fires on EVERY width-n input — it errs
on every OFF-labeled certificate point, so it does not defeat
resistance (see `resistsC_offPoint`). -/
theorem junk_const_true_fires (n : Nat) (g : MidRich) (hjunk : ∀ i ∈ g.wires, n ≤ i)
    (htrue : g.tt.getD 0 false = true) (a : List Bool) (ha : a.length = n) :
    midEvalR (normalizeRich n g) a = true := by
  have h := junk_gate_normalized n g hjunk a ha
  rw [h.2, htrue]

/-- **THE OFF POINT IS FORCED BY THE S0 RECEIPT AT A POSITIVE BUDGET:**
a uniform certificate resisting every s-term DNF with `s ≥ 1` carries an
OFF-labeled point — the all-any full-width term fires everywhere, so an
all-ON certificate cannot resist. This is what discharges the
constant-TRUE junk gate in the unrestricted transport: such a gate errs
on the OFF point, so the junk decision "handle in the transport" closes
without any class discipline. -/
theorem resistsC_offPoint {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (hs : 0 < s) (h : B5C.ResistsC cert s) :
    ∃ a ∈ cert, satOfBits a = false := by
  have hlen : (List.replicate s (anyTerm n)).length = s := by
    simp [List.length_replicate]
  obtain ⟨a, ha, hne⟩ := h _ hlen
  refine ⟨a, ha, ?_⟩
  cases hl : satOfBits a with
  | false => rfl
  | true =>
    exfalso
    have hval : dnfVal (List.replicate s (anyTerm n)) a = true := by
      show (List.replicate s (anyTerm n)).any (fun t => termSat t a) = true
      rw [List.any_eq_true]
      refine ⟨anyTerm n, ?_, anyTerm_fires n a (hunif a ha)⟩
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    rw [hval, hl] at hne
    simp at hne

/-! ### 2. THE UNRESTRICTED TRANSPORT (closing RR2) -/

/-- **THE UNRESTRICTED RICH-AC0 RESISTANCE CLAUSE**: every rich circuit
of richSize `s` with support ≤ `w` — READING ANY WIRES WHATSOEVER, no
`richWidth n` side condition, NO junk exclusion — errs on SOME
certificate point. -/
def ResistsRichUnrestricted (cert : List (List Bool)) (s w : Nat) : Prop :=
  ∀ c : Ac0Rich, richSize c = s → richSupportW c w →
    ∃ a ∈ cert, evalRich c a ≠ satOfBits a

/-- **THE UNRESTRICTED TRANSPORT (RR2 CLOSED)**: the uniform S0
resistance clause at the `s·2^w` budget implies the unrestricted rich
resistance. The route: normalize (the eval identity on the cert points,
`evalRich_agree_on_points`), then the normalized circuit is full-width
at the same richSize and support, so BR3-b's flattening + junkTerm
padding argument fires verbatim. The constant-TRUE junk gates need no
exclusion: they flatten to `anyTerm`-shaped terms and the contrapositive
argument never assumes the certificate all-ON (see `resistsC_offPoint`
for why it cannot be). -/
theorem resistsRich_unrestricted (n : Nat) (cert : List (List Bool)) (s w : Nat)
    (hunif : ∀ a ∈ cert, a.length = n)
    (hres : B5C.ResistsC cert (s * 2 ^ w)) :
    ResistsRichUnrestricted cert s w := by
  intro c hs hsup
  by_contra hno
  push_neg at hno
  have hcorr : ∀ a ∈ cert, evalRich c a = satOfBits a := hno
  have hsize : richSize (normalizeRich_circuit n c) = s := by
    rw [normalizeRich_size]; exact hs
  have hsup' : richSupportW (normalizeRich_circuit n c) w :=
    normalizeRich_supportW n c w hsup
  have hwidth' : richWidth n (normalizeRich_circuit n c) := normalizeRich_richWidth n c
  have hlen : (flattenRich n (normalizeRich_circuit n c)).length ≤ s * 2 ^ w := by
    have h0 := flattenRich_length_le n (normalizeRich_circuit n c) w hsup'
    rwa [hsize] at h0
  have hpadlen : (List.replicate
      (s * 2 ^ w - (flattenRich n (normalizeRich_circuit n c)).length) (junkTerm n)
      ++ flattenRich n (normalizeRich_circuit n c)).length = s * 2 ^ w := by
    rw [List.length_append, List.length_replicate]
    omega
  obtain ⟨a, ha, hne⟩ :=
    hres (List.replicate
      (s * 2 ^ w - (flattenRich n (normalizeRich_circuit n c)).length) (junkTerm n)
      ++ flattenRich n (normalizeRich_circuit n c)) hpadlen
  have hval : dnfVal (List.replicate
      (s * 2 ^ w - (flattenRich n (normalizeRich_circuit n c)).length) (junkTerm n)
      ++ flattenRich n (normalizeRich_circuit n c)) a = satOfBits a := by
    rw [dnfVal_eq_live n _ a (hunif a ha), List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx => by
        rw [List.eq_of_mem_replicate hx]
        intro hdec
        exact junkTerm_len_ne n (of_decide_eq_true hdec)),
      List.filter_eq_self.mpr (fun t ht => by
        rw [flattenRich_fullwidth n (normalizeRich_circuit n c) t ht]; simp),
      List.nil_append,
      ← flattenRich_eval n (normalizeRich_circuit n c) a (hunif a ha) hwidth',
      ← normalizeRich_circuit_eval n c a (hunif a ha)]
    exact hcorr a ha
  exact hne hval

/-! ### 3. THE AC0CIRC3 DICHOTOMY: the per-gate normalization `normGate` -/

/-- The wire reading's append split (the banked `termGates_append_last`
generalized to an arbitrary tail). -/
theorem termGates_append : ∀ (xs ys : List Lit) (a : List Bool) (i : Nat),
    termGates (xs ++ ys) a i =
      (termGates xs a i && termGates ys a (i + xs.length)) := by
  intro xs
  induction xs with
  | nil => intro ys a i; rfl
  | cons x xs ih =>
    intro ys a i
    simp only [List.cons_append, List.length_cons, termGates]
    rw [ih ys a (i + 1), Bool.and_assoc,
      show i + (xs.length + 1) = i + 1 + xs.length from by omega]

/-- A `Lit.one` at a position ≥ n kills the wire reading's AND: the
wire reads `false` past the input's end, and `Lit.one` refuses `false`. -/
theorem termGates_contains_one_past : ∀ (t : List Lit) (a : List Bool) (n i : Nat),
    a.length = n → n ≤ i → Lit.one ∈ t → termGates t a i = false := by
  intro t
  induction t with
  | nil => intro a n i _ _ h; simp at h
  | cons x xs ih =>
    intro a n i ha hle h
    show (litGate x (a.getD i false) && termGates xs a (i + 1)) = false
    rw [List.mem_cons] at h
    rcases h with rfl | h'
    · have hbit : a.getD i false = false := getD_offlen a i (by rw [ha]; omega)
      rw [hbit]
      rfl
    · rw [ih a n (i + 1) ha (by omega) h', Bool.and_false]

/-- A tail past the width with no `Lit.one` is satisfied: every wire it
reads is `false`, and `zero`/`any` accept `false`. -/
theorem termGates_tail_true : ∀ (t : List Lit) (a : List Bool) (n i : Nat),
    a.length = n → n ≤ i → (∀ x ∈ t, x ≠ Lit.one) → termGates t a i = true := by
  intro t
  induction t with
  | nil => intro a n i _ _ _; rfl
  | cons x xs ih =>
    intro a n i ha hle hall
    show (litGate x (a.getD i false) && termGates xs a (i + 1)) = true
    have hbit : a.getD i false = false := getD_offlen a i (by rw [ha]; omega)
    cases x with
    | zero =>
      rw [hbit]
      show (true && termGates xs a (i + 1)) = true
      rw [Bool.true_and]
      exact ih a n (i + 1) ha (by omega) (fun y hy => hall y (by simp [hy]))
    | one => exact absurd rfl (hall Lit.one (by simp))
    | any =>
      rw [hbit]
      show (true && termGates xs a (i + 1)) = true
      rw [Bool.true_and]
      exact ih a n (i + 1) ha (by omega) (fun y hy => hall y (by simp [hy]))

/-- The wire reading's position characterization. -/
theorem termGates_true_iff : ∀ (t : List Lit) (a : List Bool) (i : Nat),
    (termGates t a i = true ↔ ∀ (j : Nat), j < t.length →
      litGate (atIdx t j) (a.getD (i + j) false) = true) := by
  intro t
  induction t with
  | nil =>
    intro a i
    constructor
    · intro _ j hj; simp at hj
    · intro _; rfl
  | cons x xs ih =>
    intro a i
    constructor
    · intro h j hj
      simp only [termGates, Bool.and_eq_true] at h
      cases j with
      | zero =>
        show litGate x (a.getD (i + 0) false) = true
        rw [Nat.add_zero]
        exact h.1
      | succ j' =>
        show litGate (atIdx xs j') (a.getD (i + (j' + 1)) false) = true
        have hrec := (ih a (i + 1)).mp h.2 j'
          (by simp only [List.length_cons] at hj; omega)
        rw [show i + (j' + 1) = (i + 1) + j' from by omega]
        exact hrec
    · intro hall
      have h1 : litGate x (a.getD i false) = true := hall 0 (by simp)
      show (litGate x (a.getD i false) && termGates xs a (i + 1)) = true
      rw [h1, Bool.true_and]
      refine (ih a (i + 1)).mpr ?_
      intro j' hj'
      rw [show (i + 1) + j' = i + (j' + 1) from by omega]
      exact hall (j' + 1) (by simp only [List.length_cons]; omega)

/-- The length of the live normalized term. -/
theorem take_append_rep_length (n : Nat) (t : List Lit) :
    (t.take n ++ List.replicate (n - (t.take n).length) Lit.any).length = n := by
  rw [List.length_append, List.length_replicate, List.length_take]
  omega

/-- **THE TYPED-SIDE GATE NORMALIZATION** (the prefix side's honest
form): if the gate's out-of-range tail (positions ≥ n) contains a
`Lit.one`, the gate is constant-false on width-n inputs and the honest
normalization is the wire-inert junk gate `junkGate n` (typed-inert
too — the junk the transports filter); otherwise the honest
normalization is the full-width term `t.take n ++ replicate (n - |take|)
any` — short gates EXTEND by inert `any` (this is where
`attack_junk_alive`'s typed-inert-but-wire-firing gates land: their
wire firing is honest, the typed reading was the artifact). -/
def normGate (n : Nat) (t : List Lit) : List Lit :=
  if Lit.one ∈ t.drop n then junkGate n
  else t.take n ++ List.replicate (n - (t.take n).length) Lit.any

/-- The wire reading's take/drop split at the width (the offset already
normalized past the zero prefix). -/
theorem termGates_split (t : List Lit) (a : List Bool) (n : Nat) :
    termGates t a 0 =
      (termGates (t.take n) a 0 && termGates (t.drop n) a (t.take n).length) := by
  conv_lhs => rw [← List.take_append_drop n t]
  rw [termGates_append, Nat.zero_add]

/-- **THE PER-GATE EVAL IDENTITY (the dichotomy's exact form)**: on a
width-n input, the wire reading of `t` IS the typed reading of
`normGate n t`. -/
theorem normGate_eval (n : Nat) (t : List Lit) (a : List Bool) (ha : a.length = n) :
    midEval t a = termSat (normGate n t) a := by
  show termGates t a 0 = termSat (normGate n t) a
  simp only [normGate]
  by_cases hj : Lit.one ∈ t.drop n
  · have hne : t.drop n ≠ [] := by
      intro h0
      rw [h0] at hj
      simp at hj
    have hgt : n < t.length := by
      have h2 : (t.drop n).length = t.length - n := by rw [List.length_drop]
      have h3 : 0 < (t.drop n).length := List.length_pos_of_mem hj
      omega
    have htaken : (t.take n).length = n := by
      rw [List.length_take]; omega
    rw [if_pos hj, termGates_split t a n,
      termGates_contains_one_past (t.drop n) a n (t.take n).length ha
        (by omega) hj]
    rw [Bool.and_false]
    symm
    have h1 : (junkGate n).length = n + 1 := by
      show (List.replicate n Lit.any ++ [Lit.one]).length = n + 1
      simp
    exact termSat_offwidth_inert (junkGate n) a (by rw [h1, ha]; omega)
  · rw [if_neg hj, termGates_split t a n]
    have hlive : termGates (t.drop n) a (t.take n).length = true := by
      cases hd : t.drop n with
      | nil => rfl
      | cons y ys =>
        have hgt : n < t.length := by
          have h2 : (t.drop n).length = t.length - n := by rw [List.length_drop]
          rw [hd] at h2
          simp only [List.length_cons] at h2
          omega
        have htaken : (t.take n).length = n := by
          rw [List.length_take]; omega
        rw [hd] at hj
        rw [htaken]
        exact termGates_tail_true (y :: ys) a n n ha (by omega)
          (fun x hx h1 => hj (h1 ▸ hx))
    rw [hlive, Bool.and_true]
    refine bool_eq_of_true_iff ?_
    have hfull : (t.take n ++ List.replicate (n - (t.take n).length) Lit.any).length
        = n := take_append_rep_length n t
    constructor
    · intro hfire
      have hpos := (termGates_true_iff (t.take n) a 0).mp hfire
      refine (termSat_len_true_iff _ a (by rw [hfull, ha])).mpr ?_
      intro j hj
      rw [hfull] at hj
      by_cases hjp : j < (t.take n).length
      · rw [atIdx_append _ _ _ hjp]
        have hp2 := hpos j hjp
        rw [Nat.zero_add] at hp2
        exact hp2
      · rw [atIdx_append_right _ _ _ (by omega),
          atIdx_replicate (n - (t.take n).length) Lit.any
            (j - (t.take n).length) (by omega)]
        simp [litGate, litSat]
    · intro hall
      have hall' := (termSat_len_true_iff _ a (by rw [hfull, ha])).mp hall
      refine (termGates_true_iff (t.take n) a 0).mpr ?_
      intro j hj
      rw [Nat.zero_add]
      have hlenle : (t.take n).length ≤ n := by rw [List.length_take]; omega
      have hj2 := hall' j (by rw [hfull]; omega)
      rw [atIdx_append _ _ _ hj] at hj2
      exact hj2

/-- **THE POSITIONAL DICHOTOMY (the deliverable's named form)**: every
gate is either full-width (every literal reads a wire < n — in the
positional reading that is exactly `t.length ≤ n`) or contains an
out-of-range literal (some position ≥ n). -/
theorem Ac0Circ3_fullwidth_or_junk (n : Nat) (t : List Lit) :
    (∀ j : Nat, j < t.length → j < n) ∨ (∃ j : Nat, n ≤ j ∧ j < t.length) := by
  by_cases h : t.length ≤ n
  · refine Or.inl (fun j hj => ?_)
    omega
  · refine Or.inr ⟨n, ?_, ?_⟩ <;> omega

/-- **THE BEHAVIORAL FULL-WIDTH-OR-JUNK DICHOTOMY (the pricing's
form)**: on a width-n input a middle gate is either CONSTANT-FALSE (its
out-of-range tail contains a `Lit.one`: the wire reads `false`, the AND
dies) or ≡ its full-width normalization `t.take n ++ replicate (n -
|t.take n|) any` (the tail's `zero`/`any` literals are satisfied or
inert). This pins where the two readings differ, and it is what kills
`attack_junk_alive`'s exhibit as a live slack: the firing-junk gate is
a POSITIONAL reading artifact, normalized away by an eval identity. -/
theorem Ac0Circ3_gate_dichotomy (n : Nat) (t : List Lit) (a : List Bool)
    (ha : a.length = n) :
    (Lit.one ∈ t.drop n ∧ midEval t a = false) ∨
      (Lit.one ∉ t.drop n ∧ midEval t a =
        termSat (t.take n ++ List.replicate (n - (t.take n).length) Lit.any) a) := by
  by_cases hj : Lit.one ∈ t.drop n
  · refine Or.inl ⟨hj, ?_⟩
    have h1 := normGate_eval n t a ha
    simp only [normGate, if_pos hj] at h1
    have h2 : (junkGate n).length = n + 1 := by
      show (List.replicate n Lit.any ++ [Lit.one]).length = n + 1
      simp
    rw [h1, termSat_offwidth_inert (junkGate n) a (by rw [h2, ha]; omega)]
  · refine Or.inr ⟨hj, ?_⟩
    have h1 := normGate_eval n t a ha
    simp only [normGate, if_neg hj] at h1
    exact h1

/-- **THE EXHIBIT, NORMALIZED** (Bridge's `attack_junk_alive` re-read):
the typed-inert-but-wire-firing gate `[Lit.zero]` at width 2 normalizes
to the full-width term `[Lit.zero, Lit.any]` — the wire reading's
firing is HONEST (the extended term genuinely accepts `[false, false]`),
so no resistance can be defeated through it. -/
theorem attack_junk_normalized :
    termSat (normGate 2 [Lit.zero]) [false, false] = true ∧
      termGates [Lit.zero] [false, false] 0 = true :=
  ⟨rfl, attack_junk_alive.2⟩

/-! ### 4. THE TRANSPORTS: R3 and R4 closed at the embedding's sizes -/

/-- **R3 CLOSED — THE UNRESTRICTED EMBEDDING TRANSPORT**: the banked
`err_embedDNF_of_resistsC` with its width side condition DROPPED: every
s-term DNF the S0 receipt resists errs, read wire-indexed, as a depth-3
circuit — regardless of the terms' widths. The out-of-range junk is
handled IN the transport: each gate normalizes to a full-width term or
to the constant-false junk (`normGate_eval`), and the normalized term
list is just more data `ResistsC` already quantifies over. -/
theorem err_embedDNF_of_resistsC_unrestricted {n : Nat} {cert : List (List Bool)}
    {s : Nat} (hunif : ∀ a ∈ cert, a.length = n) (h : B5C.ResistsC cert s)
    (terms : List (List Lit)) (hlen : terms.length = s) :
    ∃ a ∈ cert, evalAC0 (embedDNF terms) a ≠ satOfBits a := by
  by_contra hno
  push_neg at hno
  have hnorm : ∀ a ∈ cert, dnfVal (terms.map (normGate n)) a = satOfBits a := by
    intro a ha
    show (terms.map (normGate n)).any (fun t => termSat t a) = satOfBits a
    rw [← hno a ha]
    show (terms.map (normGate n)).any (fun t => termSat t a)
        = terms.any (fun g => midEval g a)
    rw [list_any_map (normGate n) (fun t => termSat t a) terms]
    exact list_any_congr _ _ terms (fun t _ => by
      rw [normGate_eval n t a (hunif a ha)])
  obtain ⟨a, ha, hne⟩ := h (terms.map (normGate n))
    (by rw [List.length_map]; exact hlen)
  exact hne (hnorm a ha)

/-- **R4 CLOSED (M1 DIRECTION)**: a uniform certificate resisting every
s-size DNF-CIRCUIT (typed reading) resists every M1-size-`s` depth-3
circuit (wire reading) — the converse transport BR3-a named. The route
is the per-gate normalization: a wire-correct circuit's normalized
typed image is a correct s-term DNF, contradicting the typed receipt. -/
theorem resistsAC0m1_of_resistsCirc {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : ResistsCirc cert s) :
    ResistsAC0 m1Size cert s := by
  intro c hcsize
  by_contra hno
  push_neg at hno
  cases c with
  | mk gs =>
    have hgs : gs.length = s := hcsize
    have hc' : B5C.ResistsC cert s := fun terms hlen => by
      obtain ⟨a, ha, hne⟩ := h terms hlen
      exact ⟨a, ha, by rwa [evalDNFC_eq_dnfVal] at hne⟩
    have hnorm : ∀ a ∈ cert, dnfVal (gs.map (normGate n)) a = satOfBits a := by
      intro a ha
      show (gs.map (normGate n)).any (fun t => termSat t a) = satOfBits a
      rw [← hno a ha]
      show (gs.map (normGate n)).any (fun t => termSat t a)
          = gs.any (fun g => midEval g a)
      rw [list_any_map (normGate n) (fun t => termSat t a) gs]
      exact list_any_congr _ _ gs (fun t _ => by
        rw [normGate_eval n t a (hunif a ha)])
    obtain ⟨a, ha, hne⟩ := hc' (gs.map (normGate n))
      (by rw [List.length_map]; exact hgs)
    exact hne (hnorm a ha)

/-- **R4 CLOSED (GATE-COUNT DIRECTION, S0 → S2)**: the banked S0
resistance clause at budget `s - 1` implies the gate-count-measured
depth-3 resistance at `s` — every `ac0Size`-s circuit has exactly `s -
1` middle gates, and each normalizes to a full-width term or to the
constant-false junk. -/
theorem resistsAC0size_of_resistsC {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : B5C.ResistsC cert (s - 1)) :
    ResistsAC0 ac0Size cert s := by
  intro c hcsize
  cases c with
  | mk gs =>
    have h1 : ac0Size (Ac0Circ3.mk gs) = 1 + gs.length := rfl
    have hgs : gs.length = s - 1 := by rw [h1] at hcsize; omega
    by_contra hno
    push_neg at hno
    have hnorm : ∀ a ∈ cert, dnfVal (gs.map (normGate n)) a = satOfBits a := by
      intro a ha
      show (gs.map (normGate n)).any (fun t => termSat t a) = satOfBits a
      rw [← hno a ha]
      show (gs.map (normGate n)).any (fun t => termSat t a)
          = gs.any (fun g => midEval g a)
      rw [list_any_map (normGate n) (fun t => termSat t a) gs]
      exact list_any_congr _ _ gs (fun t _ => by
        rw [normGate_eval n t a (hunif a ha)])
    obtain ⟨a, ha, hne⟩ := h (gs.map (normGate n))
      (by rw [List.length_map]; exact hgs)
    exact hne (hnorm a ha)

/-- The same gate-count transport from the S1 circuit form. -/
theorem resistsAC0size_of_resistsCirc {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : ResistsCirc cert (s - 1)) :
    ResistsAC0 ac0Size cert s :=
  resistsAC0size_of_resistsC hunif (fun terms hlen => by
    obtain ⟨a, ha, hne⟩ := h terms hlen
    exact ⟨a, ha, by rwa [evalDNFC_eq_dnfVal] at hne⟩)

/-- **R4 CLOSED (GATE-COUNT DIRECTION, S2 → S0)**: the converse — a
uniform certificate resisting every gate-count-`s` depth-3 circuit
resists every `(s-1)`-term DNF. The live part is padded to exactly
`s - 1` gates with the wire-inert junk gate (`termGates_junkGate`), and
the all-junk case splits by the certificate's ON point exactly as the
banked M1 transport does (no ON point ⇒ the M1-kill's padding circuit
itself defeats the clause). -/
theorem resistsC_of_resistsAC0size {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (hs : 1 ≤ s)
    (h : ResistsAC0 ac0Size cert s) : B5C.ResistsC cert (s - 1) := by
  intro terms hlen
  by_cases hempty : (terms.filter (fun t : List Lit => t.length = n)) = []
  · -- the all-junk DNF: constant-false on the certificate
    by_cases hon : ∃ a₀ ∈ cert, satOfBits a₀ = true
    · obtain ⟨a₀, ha₀, hlab⟩ := hon
      refine ⟨a₀, ha₀, ?_⟩
      rw [dnfVal_eq_live n terms a₀ (hunif a₀ ha₀), hempty]
      show (false : Bool) ≠ satOfBits a₀
      rw [hlab]
      simp
    · -- no ON point: the padding-only circuit (s - 1 junkGates,
      -- ac0Size s) is correct on cert, killing the clause
      exfalso
      have hnil : onPts cert = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha hla => hon ⟨a, ha, hla⟩)
      have h0 : onCount cert = 0 := by
        show (onPts cert).length = 0
        simp [hnil]
      obtain ⟨c, hsize, hcorr⟩ :=
        defeats_by_pointTerms n cert (s - 1) hunif (by rw [h0]; omega)
      have hac0 : ac0Size c = s := by
        cases c with
        | mk gs =>
          have h1 : m1Size (Ac0Circ3.mk gs) = gs.length := rfl
          have h2 : ac0Size (Ac0Circ3.mk gs) = 1 + gs.length := rfl
          rw [h1] at hsize
          rw [h2]
          omega
      obtain ⟨a, ha, hne⟩ := h c hac0
      exact hne (hcorr a ha)
  · -- the live remainder: pad with wire-inert junk to exactly s - 1 gates
    obtain ⟨t₀, ht₀mem⟩ :=
      List.exists_mem_of_ne_nil (terms.filter (fun t : List Lit => t.length = n)) hempty
    have hsub : (terms.filter (fun t : List Lit => t.length = n)).length ≤ s - 1 := by
      have h0 := List.length_filter_le (fun t : List Lit => t.length = n) terms
      rw [hlen] at h0
      omega
    have hpadlen : (List.replicate
        ((s - 1) - (terms.filter (fun t : List Lit => t.length = n)).length)
        (junkGate n)
        ++ terms.filter (fun t : List Lit => t.length = n)).length = s - 1 := by
      rw [List.length_append, List.length_replicate]
      omega
    have hac0 : ac0Size (Ac0Circ3.mk (List.replicate
        ((s - 1) - (terms.filter (fun t : List Lit => t.length = n)).length)
        (junkGate n)
        ++ terms.filter (fun t : List Lit => t.length = n))) = s := by
      show 1 + (List.replicate
        ((s - 1) - (terms.filter (fun t : List Lit => t.length = n)).length)
        (junkGate n)
        ++ terms.filter (fun t : List Lit => t.length = n)).length = s
      rw [List.length_append, List.length_replicate]
      omega
    obtain ⟨a, ha, hne⟩ := h _ hac0
    refine ⟨a, ha, ?_⟩
    rw [dnfVal_eq_live n terms a (hunif a ha),
      ← evalAC0_eq_dnfVal_fullwidth
        (terms.filter (fun t : List Lit => t.length = n)) a
        (fun t ht => by
          have hw : t.length = n := by simpa using (List.mem_filter.mp ht).2
          rw [hw, hunif a ha]),
      ← evalAC0_pad_front n (terms.filter (fun t : List Lit => t.length = n))
        ((s - 1) - (terms.filter (fun t : List Lit => t.length = n)).length) a
        (hunif a ha)]
    exact hne

/-! ### 5. THE BANKED CONSUMPTIONS RE-STATED WIDTH-FREE
(the window→uniform step's first piece: `richWidth` gone, same banked
fan-in bounds, NO new (s, w) corner) -/

/-- A5 resists every richSize-1 support-1 rich circuit READING ANY
WIRES (was `ResistsRich A5 1 1 8`). -/
theorem a5_rich_resists_unrestricted : ResistsRichUnrestricted A5 1 1 :=
  resistsRich_unrestricted 8 A5 1 1 a5_uniform a5_resistsC2

/-- A5's constant-gates corner, width-free. -/
theorem a5_rich_resists_constGates_unrestricted : ResistsRichUnrestricted A5 2 0 :=
  resistsRich_unrestricted 8 A5 2 0 a5_uniform a5_resistsC2

/-- Cert5's SUPPORT-2 SINGLE GATE corner (the XOR shape), width-free. -/
theorem cert5_rich_resists_unrestricted : ResistsRichUnrestricted Cert5 1 2 :=
  resistsRich_unrestricted 8 Cert5 1 2 cert5_uniform
    (resistsC_monotone_down cert5_resistsC5 (by omega) (by omega) (by omega))

/-- Cert5's `(2, 1)` corner, width-free. -/
theorem cert5_rich_resists_support1_unrestricted : ResistsRichUnrestricted Cert5 2 1 :=
  resistsRich_unrestricted 8 Cert5 2 1 cert5_uniform
    (resistsC_monotone_down cert5_resistsC5 (by omega) (by omega) (by omega))

/-- A3set k's `(1, 0)` corner at every width k+4 — now reading ANY
wires (the unrestricted statement is itself width-free in `n`). -/
theorem a3set_rich_resists_const_unrestricted (k : Nat) :
    ResistsRichUnrestricted (A3set k) 1 0 :=
  resistsRich_unrestricted (k + 4) (A3set k) 1 0 (a3set_uniform k) (a3set_resistsC1 k)

/-! ### 6. THE PRICING SUMMARY (what closed, what the math said) -/

/-! **THE CONSTANT-GATE CRUX, RESOLVED FROM `patIdx`'S SEMANTICS.**
On a width-n input, `patIdx ws a` reads `a.getD w false` on wire `w`,
and `a.getD w false = false` for every `w ≥ n` (`getD_offlen`). Hence
(i) the rows a width-n input reaches are exactly the junk-zero rows —
one per live pattern — so the junk-zero pinning IS the honest
restriction and `normalizeRich_eval` holds unconditionally; (ii) a
fully-junk gate normalizes to a CONSTANT gate of value `tt.getD 0
false`; (iii) a constant-TRUE gate fires everywhere and errs on every
OFF-labeled point, and `resistsC_offPoint` shows a resisting
certificate at a positive budget always carries an OFF point — so the
unrestricted resistance is TRUE over the FULL class with NO exclusion,
and the pricing's junk decision (handle in the transport, no class
discipline) survives verbatim.

**THE OR-EXTENSION DISCREPANCY, NAMED.** The pricing's non-junk-consistent
form ("the table = the OR-extension over the dropped wires") is NOT the
identity-compatible form: on width-n inputs the dropped wires' bits are
constantly `false`, so a row with a junk bit 1 is unreachable and ORing
it in would change the gate's width-n behavior (a gate `wires = [0,
10]`, `tt = [false, true, false, false]` at n = 8 is constant-FALSE on
width-8 inputs; its OR-extension is constant-TRUE — the eval identity
FAILS for the OR-extension exactly there). `junkConsistent` is defined
as the pricing defines it, and `orExtendVal_eq_pinned` proves the two
descriptions coincide exactly under junk-consistency; the banked
normalization is the junk-zero pinning, the form whose eval identity
holds.

**WHAT CLOSED.** RR2 (the width-unrestricted attacking side, rich
side): `resistsRich_unrestricted`, with the five banked consumption
instances re-stated width-free. BR3-a's R3 (the unrestricted embedding
transport): `err_embedDNF_of_resistsC_unrestricted`. BR3-a's R4 (the
converse transports at the embedding's sizes, both measures, uniform
certs): `resistsAC0m1_of_resistsCirc` (M1),
`resistsAC0size_of_resistsC` / `resistsAC0size_of_resistsCirc` and
`resistsC_of_resistsAC0size` (gate count, both directions). The
dichotomy: `Ac0Circ3_fullwidth_or_junk` (positional) and
`Ac0Circ3_gate_dichotomy` (behavioral, per gate), with
`normGate_eval` the exact pin of where the two readings differ.

**NO NEW RECEIPT, NO NEW (s, w) CORNER, NO NEW RESISTANCE ANYWHERE:**
the same banked fan-in bounds (A5 at 2, Cert5 at 5, A3set at 1 ∀k),
now width-free. Arm-free throughout (normalization = eval identities +
finite bookkeeping, no LP anywhere). Nothing past the rich encoding
and the embedding sizes; no S3 content. RR1 (duplicate-support
reduction) and RR3 (the thin window) carry forward untouched. -/
