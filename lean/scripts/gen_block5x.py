"""gen_block5x.py — the Block5x generator (crash-resilient, incremental).

Usage:  python gen_block5x.py N     (emit sections 0..N into Block5x.lean)

Data: regenerated with the dag_census_ext INSTRUMENT'S OWN functions
(build_leaves / census_plain / census_notref) and cached in data_cache.json
on first use; every count cross-checked against dag_census_ext.json by
verify_block5x.py (ALL CHECKS PASS). NO P vs NP claim anywhere.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
OUT = os.path.join(ROOT, 'LeanReceipts', 'Block5x.lean')
CACHE = os.path.join(HERE, 'data_cache.json')
INST = os.path.abspath(os.path.join(
    ROOT, '..', 'PvNP-Lean', 'runs', 'instruments', 'dag_census_ext.py'))


# ----------------------------------------------------------------- the data
def build_data():
    import importlib.util
    import numpy as np
    spec = importlib.util.spec_from_file_location('dce_lib', INST)
    dce = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dce)

    data = {}
    for n in (4, 5):
        inputs, T, Tarr, N_IN = dce.build_T(n)
        lv2, _ = dce.build_leaves(n, inputs, N_IN, 2)
        lw2 = [m for _, _, m in lv2]
        assert lv2[0][0] == () and lv2[0][1] == (0,), lv2[0]  # the constant-false rep heads
        data['leaves%d' % n] = [[list(S), list(tt)] for S, tt, _ in lv2]
        data['leafMasks%d' % n] = [int(m) for _, _, m in lv2]
        if n == 4:
            lv3, _ = dce.build_leaves(n, inputs, N_IN, 3)
            assert lv3[0][0] == () and lv3[0][1] == (0,)
            data['leaves4w3'] = [[list(S), list(tt)] for S, tt, _ in lv3]
        # the positive class words at s<=3 (the closure census) ...
        cen3 = dce.census_plain(lw2, 3, 'plain3', lambda m: None)
        pos = sorted(set(int(m) for m in cen3['all_masks']))
        # ... and the notref class words at s<=3 (the exhaustive form census)
        ords = np.argsort(cen3['all_masks'], kind='stable')
        sm = cen3['all_masks'][ords]
        ss = cen3['all_sizes'][ords]

        def plain_min_size(m, _sm=sm, _ss=ss):
            p = int(np.searchsorted(_sm, np.uint32(m & 0xFFFFFFFF)))
            if p < _sm.size and int(_sm[p]) == (int(m) & 0xFFFFFFFF):
                return int(_ss[p])
            return None

        nr = dce.census_notref(lw2, N_IN, 3, plain_min_size)
        nrw = sorted(int(m) for m in nr['words'])
        assert pos == nrw, (n, len(pos), len(nrw))
        data['posWords%d' % n] = pos
        data['nrWords%d' % n] = nrw
    return data


def get_data():
    if os.path.exists(CACHE):
        return json.load(open(CACHE))
    data = build_data()
    json.dump(data, open(CACHE, 'w'))
    return data


D = get_data()

# ------------------------------------------------------------ Lean emitters
def b(x):
    return 'true' if x else 'false'


def pt(s):
    """the Bool-list literal for the MSB-first point string s."""
    return '[' + ', '.join(b(c == '1') for c in s) + ']'


def gate_lit(S, tt):
    """the MidRich literal for the leaf (wires S ascending, tt)."""
    k = len(S)
    if k == 0:
        return 'G0c %s' % b(tt[0])
    if k == 1:
        return 'G1 %d %s %s' % (S[0], b(tt[0]), b(tt[1]))
    if k == 2:
        return 'G2 %d %d (by omega) %s' % (S[0], S[1], ' '.join(b(t) for t in tt))
    if k == 3:
        return 'G3 %d %d %d (by omega) (by omega) (by omega) %s' % (
            S[0], S[1], S[2], ' '.join(b(t) for t in tt))
    raise ValueError(k)


def leaf_space(name, leaves):
    items = [gate_lit(S, tt) for S, tt in leaves[1:]]
    lines = ['def %s : List MidRich :=' % name, '    cutEx_false :: [']
    cur = '    '
    for i, it in enumerate(items):
        tok = it + (', ' if i < len(items) - 1 else '')
        if len(cur) + len(tok) > 92:
            lines.append(cur)
            cur = '    ' + tok
        else:
            cur += tok
    lines.append(cur + ']')
    return '\n'.join(lines)


def nat_list(name, nums):
    lines = ['def %s : List Nat := [' % name]
    cur = '  '
    for i, v in enumerate(nums):
        tok = str(v) + (',' if i < len(nums) - 1 else '')
        if len(cur) + len(tok) + 2 > 88:
            lines.append(cur)
            cur = '  ' + tok + ' '
        else:
            cur += tok + ' '
    lines.append(cur + ']')
    return '\n'.join(lines)


def point_name(n, s):
    return 'pA%d_%s' % (n, s)


def mem_chain(idx, total):
    """the Or-chain proving membership at position idx of a `total`-list."""
    return 'Or.' + '.inr (' * (total - 1 - idx) + 'Or.inl rfl' + ')' * (total - 1 - idx)


def mem_bridge(lst, cert, cert_items, offs):
    """the membership bridge: ∀ a ∈ lst, a ∈ cert (the rcases chain down
    the OFF list; each OFF point's position in the cert gives the chain)."""
    off_pos = [(i, s) for i, s in enumerate(cert_items) if s in offs]
    L = ['theorem %s_mem_%s : ∀ a ∈ %s, a ∈ %s := by' % (lst, cert, lst, cert),
         '  intro a ha']
    for k in range(len(off_pos)):
        L.append('  rcases List.mem_cons.mp ha with rfl | ha')
        L.append('  · exact List.mem_cons.mpr %s'
                 % mem_chain(off_pos[k][0], len(cert_items)))
        if k == len(off_pos) - 1:
            L.append('  · simp at ha')
    return '\n'.join(L)


def sat_off_lemma(name, lst, cert_items, offs, pin):
    """the packaged OFF sat pins: ∀ a ∈ lst, satOfBits a = false."""
    pos = [s for s in cert_items if s in offs]
    L = ['theorem %s : ∀ a ∈ %s, satOfBits a = false := by' % (name, lst),
         '  intro a ha']
    for k in range(len(pos)):
        L.append('  rcases List.mem_cons.mp ha with rfl | ha')
        L.append('  · exact %s' % pin(pos[k]))
        if k == len(pos) - 1:
            L.append('  · simp at ha')
    return '\n'.join(L)


A4 = ['0100', '0000', '1000', '1001', '0101', '1010',
      '0110', '0001', '0010', '1100']
ON4 = ['0100', '1000', '0101']
OFF4 = ['0000', '1001', '1010']
A5 = ['01000', '00000', '10000', '10100', '01100', '11000']
ON5 = ['01000', '10000', '01100']
OFF5 = ['00000', '10100', '11000']
OFF4W3 = ['0000', '1001', '1010', '0001', '0010', '1100']
A4CERT = A4[:6]
A5CERT = A5

SECTIONS = []


def S(code):
    SECTIONS.append(code)


# ============================================================== SECTION 0
S('''/-!
# B5X / THE DAG-CENSUS-EXT RECEIPTS' LEAN CONSUMPTION (pieces 2-4)

The frontier's receipts' Lean consumption: the DAG-census-extension's
empirical verdicts (record/data/dag_census_ext.json, 254 KB, 28 rungs)
turned into kernel-checked theorems at the emitted windows. An INDEPENDENT
new file, touching nothing existing. The bank, riding the banked encodings
(B5H's `DagGate` = leaf | ref; B5O's `DagGateN` = leaf | ref | notref) and
B5V's class-exact machinery (`dag_function_identity`, `padding_closure`,
`orEvalR`, `reachLeafList`):

- **THE DEPTH RECEIPTS (piece 2):** at the emitted depth windows
  (n=4/5, s=4,5): the no-admissible-circuit WITNESS as a Lean theorem —
  the emitted class data (the leaf spaces `leafSpace4`/`leafSpace5`, the
  banked ≤2-wire leaf spaces, deduped by fired-set: 70/112 leaves, the
  closure census's own order) + the hard ON point's uncoverability
  kernel-checked (`decide` over the finite leaf class): NO circuit built
  from the emitted leaf space whose fired-set misses every OFF cert point
  fires at the hard ON point (the instrument's "admissible" = silent at
  the OFF points; "covers" = fires). THE HONEST SCOPE: the emitted class
  (the ≤2-wire leaf space; the enumeration scope stated in the ledger;
  the closure construction is data-side). The instrument-faithful
  corollary: at the emitted certs the class's cert-correct set is EMPTY
  (the hard ON point cannot join the cert as an err) — banked as a
  VACUITY datum, never as a supply datum (the F-A3 rule).
- **THE NOTREF ABSORPTION (piece 3):** at the emitted (n=4, s≤3) and
  (n=5, s≤3) windows: the DagGateN class's word set EQUALS the DagGate
  class's word set — kernel-checked by the finite enumeration (the two
  emitted sorted word lists are `decide`-equal: 3,178 = 3,178 at n=4;
  23,564 = 23,564 at n=5; zero notref-in-minrep, zero notref-only words,
  per the JSON). The structural reading is banked AS THEOREMS: the flip
  lemma (`flipLeaf_eval` — the notref's content beyond the ref is exactly
  `Bool.not`), the canonical-form absorption (`canonN_absorbed` — every
  notref-including canonical form's function is realized by a
  positive-only leaf list of the same support), and the embedding
  (`pos_embeds_N` — every DagGate circuit embeds into Ac0DagN with the
  same function). THE HONEST SCOPE: the class-level absorption at the
  emitted windows — the lift from arbitrary Ac0DagN circuits to the
  canonical forms (the ref/notref-chain collapse) is data-side, named in
  the ledger, NOT claimed as a general lemma.
- **THE W=3 COLLAPSE EXHIBIT (piece 4's banked negative):** the
  falsifier-as-theorem pattern (the `dichotomy_half_dies` precedent): the
  emitted exhibit — the support-3 leaf (wires [0,1,2], tt rows {2,3,4}
  true) realizing a FULL-CORRECT SAT_5 circuit at ONE gate — as Lean
  literals with the correctness+coverage kernel-checked over all 32
  inputs (`ex5_full`, `ex5_correct`, `ex5_no_errs` — the errs set is
  empty: the falsifier kills the errs datum at THIS window). THE HONEST
  SCOPE: THIS window (n=5), the counterexample banked; the transport
  boundary's w-dependence kernel-checked on the other sides (the n=4 w=3
  uncoverability witness at the s≥2 rung cert; the n=5 w=2 side = the
  depth receipts themselves), and the s=1 rows' solver-trusted packing
  verdicts flagged OUT of the kernel scope in the ledger.
- **THE PACKAGING:** per-window theorems + the packaged conjunction
  (`block5x_packaged`) + the honest-scope ledger (mirroring B5U's shape).

## §A. THE REDUCTION (the leaf-level form of the WITNESS)

Under the banked encoding a `ref` is a pure alias (B5H `dagGateVal_ref`),
so a circuit's function is the flat OR of its reachable leaves' MidRich
evals (B5V `dag_function_identity`). The OR's silence at a point is the
CONJUNCTION of the leaves' silences; the OR's firing is the DISJUNCTION
of the firings. Hence, for ANY leaf space:

  (a circuit exists that is silent at all OFF points and fires at ON)
    ⟺ (a SINGLE leaf exists that is silent at all OFF points and fires
       at ON — a "clean leaf").

The instrument's WITNESS ("no admissible circuit covers ON point p") is
therefore a LEAF-SPACE datum, and the Lean check is `decide` over the
emitted leaf list (`leafSpace4_notclean` / `leafSpace5_notclean` /
`leafSpace4w3_notclean`), consumed by the class-level theorems below at
both the OR-function level (`no_clean_datum`) and the circuit level
(`class_witness`), per window and per emitted budget. The check is
budget-independent (the proof never uses the gate bound) — the emitted
rungs' budgets (s=4,5 / s=2,3) ride the statements for parity with the
bank; the stronger budget-free reading is packaged too.

## §B. THE HONESTY

Every definition below is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. There is NO P = NP claim and NO P != NP
claim of any kind here or downstream. NO P vs NP claim anywhere. A
negative datum (the w=3 collapse) is banked AS the counterexample it is;
a vacuous cell (the empty cert-correct class at the depth certs) is
banked VACUOUS, never as a supply datum. The remaining fills are named
in the ledger (§F at the file's end).
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5X

open B5H B5O B5V B5U B5J

/-! ### 0. THE HELPERS (the w=3 gate constructor, the flip, the mask) -/

/-- **THE THREE-WIRE GATE** (the w=3 fragment's literal constructor; tt of
length 8, MSB-first over [w1, w2, w3] — the banked midEvalR/patIdx row
convention, B5Q's G2 pattern extended). -/
def G3 (w1 w2 w3 : Nat) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : MidRich :=
  MidRich.mk [w1, w2, w3] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (List.nodup_cons.mpr ⟨fun hmem => by
        rcases List.mem_cons.mp hmem with h | h
        · exact h12 h.symm
        · rcases List.mem_cons.mp h with h' | h'
          · exact h13 h'.symm
          · exact h13 h',
      List.nodup_cons.mpr ⟨fun hmem => h23 (List.mem_singleton.mp hmem),
        List.nodup_singleton w3⟩⟩)

/-- The truth-table flip's row transfer (in-range only — the fallback row
is NOT negated, and `patIdx` stays in range by `patIdx_lt` + `hlen`). -/
theorem getD_map_not : ∀ (l : List Bool) (n : Nat), n < l.length →
    (l.map not).getD n false = !(l.getD n false) := by
  intro l
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ n' =>
      rw [show (not x :: xs.map not).getD (n' + 1) false
              = (xs.map not).getD n' false from rfl,
          show (x :: xs).getD (n' + 1) false = xs.getD n' false from rfl]
      refine ih n' ?_
      have hz : n' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      omega

/-- **THE FLIPPED LEAF** (the notref's content beyond the ref, in leaf
form): the same wires, the truth table mapped through `Bool.not` — the
support is UNCHANGED (the structural nucleus of the notref absorption:
within the banked leaf space, the complement of a ≤w-wire function is a
≤w-wire function). -/
def flipLeaf (g : MidRich) : MidRich :=
  ⟨g.wires, g.tt.map not, by rw [List.length_map]; exact g.hlen, g.hnodup⟩

/-- **THE FLIP LEMMA (the notref's zero-bit price, in leaf form):** the
flipped leaf's value at `a` is exactly the negation of the leaf's value —
`Bool.not` is the notref's entire content beyond the ref
(B5O `notref_val_flip`'s leaf-space mirror). -/
theorem flipLeaf_eval (g : MidRich) (a : List Bool) :
    midEvalR (flipLeaf g) a = !(midEvalR g a) := by
  show (g.tt.map not).getD (patIdx g.wires a) false
      = !(g.tt.getD (patIdx g.wires a) false)
  refine getD_map_not _ _ ?_
  have h1 : patIdx g.wires a < 2 ^ g.wires.length := patIdx_lt g.wires a
  rw [← g.hlen] at h1
  exact h1

/-- **THE MASK** of a gate over the width-`n` window (bit `k` = the gate
fires at `bitsOf n k` — the instrument's mask convention, MSB-first). -/
def maskOf (n : Nat) (g : MidRich) : Nat :=
  (List.range (2 ^ n)).foldl
    (fun acc k => if midEvalR g (bitsOf n k) then acc + 2 ^ k else acc) 0

/-- The 16-bit complement (the n=4 window's atom complement). -/
def comp16 (m : Nat) : Nat := 65535 ^^^ m

/-- The 32-bit complement (the n=5 window's atom complement). -/
def comp32 (m : Nat) : Nat := 4294967295 ^^^ m

/-! ### 0b. THE LIST HELPERS (all/any extraction, the atIdx bridge) -/

/-- The all-check's extraction (own form). -/
theorem allP_mem {α : Type} {p : α → Bool} :
    ∀ (l : List α) (g : α), l.all p = true → g ∈ l → p g = true := by
  intro l
  induction l with
  | nil => intro g _ hmem; exact absurd hmem (List.not_mem_nil g)
  | cons x xs ih =>
    intro g h hmem
    rw [List.all_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact ih g h.2 hmem'

/-- The all-check's members-transfer form (the per-leaf datum). -/
theorem allP_forall {α : Type} {p : α → Bool} {l : List α}
    (h : l.all p = true) : ∀ g ∈ l, p g = true :=
  allP_mem l g h

/-- The any-check's witness extraction (own form). -/
theorem anyP_ex {α : Type} {p : α → Bool} {l : List α} (h : l.any p = true) :
    ∃ x, x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.any_cons] at h
    cases hb : p x with
    | true => exact ⟨x, List.mem_cons_self .., hb⟩
    | false =>
      rw [hb] at h
      simp only [Bool.false_or] at h
      obtain ⟨y, hy, hpy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- The any-congruence over a common list (pointwise, membership-scoped). -/
theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, List.any_cons, h x (List.mem_cons_self ..)]
    exact congrArg (fun b => q x || b) ih

/-- The any-congruence across a map (the mapped list's any vs the source
list's any, pointwise). -/
theorem any_map_congr {α β : Type} (f : α → β) (l : List α) (p : β → Bool)
    (q : α → Bool) (h : ∀ x ∈ l, p (f x) = q x) :
    (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.any_cons, List.any_cons,
        h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- The in-range `getD` membership bridge. -/
theorem getD_mem_of_lt {α : Type} [Inhabited α] (l : List α) (d : α) :
    ∀ n : Nat, n < l.length → l.getD n d ∈ l := by
  intro l
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => exact List.mem_cons_self ..
    | succ n' =>
      refine List.mem_cons_of_mem _ (ih n' ?_)
      have hz : n' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      exact hz

/-- The `atIdx`-membership bridge (the `atIdx` accessor's in-range
membership — the B5V statements' `atIdx` form bridged to plain `∈`). -/
theorem atIdx_mem_bridge {α : Type} [Inhabited α] :
    ∀ (l : List α) (k : Nat), k < l.length → atIdx l k ∈ l := by
  intro l
  induction l with
  | nil => intro k h; exact absurd h (Nat.not_lt_zero k)
  | cons x xs ih =>
    intro k h
    cases k with
    | zero => exact List.mem_cons_self ..
    | succ k' =>
      refine List.mem_cons_of_mem _ (ih k' ?_)
      have hz : k' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      exact hz

/-- The `atIdx`-map transfer (in-range). -/
theorem atIdx_mapP {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) :
    ∀ (l : List α) (i : Nat), i < l.length →
      atIdx (l.map f) i = f (atIdx l i) := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero i)
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i' =>
      rw [show atIdx (f x :: xs.map f) (i' + 1) = atIdx (xs.map f) i' from rfl,
          show atIdx (x :: xs) (i' + 1) = atIdx xs i' from rfl]
      refine ih i' ?_
      have hz : i' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      omega

/-- The any-over-map transfer (own form). -/
theorem any_mapP {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).any q = l.any (fun x => q (f x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.any_cons, List.any_cons, ih]
    rfl

/-! ### 0c. THE CLASS-LEVEL FORMS (the WITNESS's two levels) -/

/-- **THE GATE MEMBERSHIP** (the emitted-class form for circuits): every
gate of `c` is a leaf whose MidRich lies in the emitted leaf list — the
class-exact hypothesis (the emitted class IS the leaf space's circuits;
the closure construction's word-set coverage is data-side, per the
ledger). -/
def GatesIn (ls : List MidRich) (c : Ac0Dag) : Prop :=
  ∀ G ∈ c.gates, ∃ g, G = DagGate.leaf g ∧ g ∈ ls

/-- The reachable leaves of a gate-member circuit all lie in the emitted
space (the reduction's membership leg; used three times below). -/
theorem reachLeaf_gates_mem (c : Ac0Dag) (ls : List MidRich)
    (hleaf : GatesIn ls c) : ∀ g ∈ reachLeafList c, g ∈ ls := by
  intro g hg
  obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
  have hmem' : atIdx c.gates k ∈ c.gates := atIdx_mem_bridge c.gates k hklt
  rw [hkG] at hmem'
  rcases hleaf _ hmem' with ⟨g', hGr, hgl⟩
  rw [DagGate.leaf.inj hGr]
  exact hgl

/-- **THE NO-CLEAN-LEAF DATUM (the OR-function level, general form):** if
the emitted leaf list has NO clean leaf (kernel-checked per window), then
every leaf-list over the emitted space that is silent at all OFF points
is silent at the hard ON point — the instrument's "no admissible circuit
covers ON point p" at the OR-function level. -/
theorem no_clean_datum (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool)
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ ls)
    (hsil : ∀ a ∈ offs, orEvalR L a = false) : orEvalR L onp = false := by
  cases hb : orEvalR L onp with
  | false => rfl
  | true =>
    exfalso
    have hb' : L.any (fun g => midEvalR g onp) = true := hb
    obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp hb'
    have hgone : ∀ a ∈ offs, midEvalR g a = false := by
      intro a ha
      cases hb2 : midEvalR g a with
      | false => rfl
      | true =>
        have hpa := hsil a ha
        have h2 : orEvalR L a = true := List.any_eq_true.mpr ⟨g, hg, hb2⟩
        rw [h2] at hpa
        exact Bool.noConfusion hpa
    have hall := allP_forall hcheck g (hsub g hg)
    have hany : offs.any (fun a => midEvalR g a) = false := by
      cases hb3 : offs.any (fun a => midEvalR g a) with
      | true =>
        obtain ⟨a, ha, hfa⟩ := List.any_eq_true.mp hb3
        rw [hgone a ha] at hfa
        exact Bool.noConfusion hfa
      | false => rfl
    rw [hany] at hall
    simp only [Bool.false_or, Bool.not_true] at hall
    rw [hge] at hall
    exact Bool.noConfusion hall

/-- **THE CLASS WITNESS (the circuit level, general form — the DEPTH
receipts' consumption):** if the emitted leaf list has NO clean leaf,
then NO circuit built from the emitted leaf space is silent at all OFF
points and fires at the hard ON point — the no-admissible-circuit
WITNESS, kernel-checked (`decide` over the finite class) and consumed at
the emitted windows. THE REDUCTION: the firing lifts to a REACHABLE leaf
that fires (`dag_function_identity`'s both directions), silence
descends to that leaf, and the leaf lies in the emitted space (the gate
membership) — the clean-leaf check kills it. -/
theorem class_witness (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool)
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (c : Ac0Dag) (hleaf : GatesIn ls c)
    (hsil : ∀ a ∈ offs, evalDag c a = false) : evalDag c onp = false := by
  cases hb : evalDag c onp with
  | false => rfl
  | true =>
    exfalso
    have hfireR : orEvalR (reachLeafList c) onp = true := by
      rw [← dag_function_identity c onp]
      exact hb
    have hsilR : ∀ a ∈ offs, orEvalR (reachLeafList c) a = false := by
      intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    have hsub := reachLeaf_gates_mem c ls hleaf
    rw [no_clean_datum ls offs onp hcheck (reachLeafList c) hsub hsilR]
      at hfireR
    exact Bool.noConfusion hfireR

/-- **THE VACUITY COROLLARY (the F-A3 rule's form):** at a cert that
contains all the OFF points plus the hard ON point, the class's
cert-correct set is EMPTY — the hard ON point cannot join the cert as an
err (no circuit can be correct on the cert). Banked VACUOUS, never as a
supply datum. -/
theorem class_dead (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool) (cert : List (List Bool))
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (c : Ac0Dag) (hleaf : GatesIn ls c)
    (hcor : ∀ a ∈ cert, evalDag c a = satOfBits a)
    (hoff : ∀ a ∈ offs, a ∈ cert) (honp : onp ∈ cert)
    (hsat_off : ∀ a ∈ offs, satOfBits a = false)
    (hsat_on : satOfBits onp = true) : False := by
  have hsil : ∀ a ∈ offs, evalDag c a = false := by
    intro a ha
    rw [hcor a (hoff a ha)]
    exact hsat_off a ha
  have h1 : evalDag c onp = false := class_witness ls offs onp hcheck c hleaf hsil
  have h2 : evalDag c onp = satOfBits onp := hcor onp honp
  rw [h1, hsat_on] at h2
  exact Bool.noConfusion h2''')

# ============================================================== SECTION 1
S('''
/-! ### 1. THE EMITTED POINTS AND THE SAT PINS (the window T-table's
statuses, kernel-checked) -/

''' + pt_defs := None)
