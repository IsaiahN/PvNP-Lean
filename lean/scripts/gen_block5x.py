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
        data['leaves%d' % n] = [[list(S), list(tt)] for S, tt, _ in lv2]
        data['leafMasks%d' % n] = [int(m) for _, _, m in lv2]
        if n == 4:
            lv3, _ = dce.build_leaves(n, inputs, N_IN, 3)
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


def leaf_space(name, leaves, wrap='/-- **THE EMITTED LEAF SPACE `%s`**'
               ' (the banked ≤w-wire leaf space, deduped by fired-set,')):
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


def nat_list(name, nums, per_line=12):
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
  rw [g.hlen] at h1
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
    have hsub : ∀ g ∈ reachLeafList c, g ∈ ls := by
      intro g hg
      obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
      have hmem' : atIdx c.gates k ∈ c.gates := atIdx_mem_bridge c.gates k hklt
      rw [hkG] at hmem'
      rcases hleaf _ hmem' with ⟨g', hGr, hgl⟩
      rw [DagGate.leaf.inj hGr]
      exact hgl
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

''' + pt_defs() + '''

/-! ### 1b. THE EMITTED CERTS (verbatim from the JSON's rows) -/

''' + cert_defs())

# ============================================================== SECTION 2
S('''
/-! ### 2. THE EMITTED LEAF SPACES (the banked class data, n=4/5, the
≤2-wire banked census's leaf space; deduped by fired-set, the closure
census's own order — the constant-false rep heads the list, so
`cutEx_false ∈ leafSpace4/5` holds by the cons) -/

''' + leaf_space('leafSpace4', D['leaves4']) + '''

''' + leaf_space('leafSpace5', D['leaves5']) + '''

/-- The emitted leaf counts (the closure census's level-1 strata:
leaves_distinct 70 at n=4, 112 at n=5 — verbatim from the JSON's
class_builds). -/
theorem leafSpace4_len : leafSpace4.length = 70 := by decide

theorem leafSpace5_len : leafSpace5.length = 112 := by decide

/-- The head pins: the emitted lists' first leaf IS the banked
constant-false rep (the padding closure's dead leaf lives in the emitted
space — the class-exact correspondence's ⇐ direction consumes this). -/
theorem cutEx_false_mem4 : cutEx_false ∈ leafSpace4 :=
  List.mem_cons.mpr (Or.inl rfl)

theorem cutEx_false_mem5 : cutEx_false ∈ leafSpace5 :=
  List.mem_cons.mpr (Or.inl rfl)

/-- **THE NO-CLEAN-LEAF CHECKS (the hard ON points' uncoverability,
kernel-checked over the emitted leaf class):** at n=4 (70 leaves) and
n=5 (112 leaves), against the DEPTH certs' three OFF points — NO leaf is
silent at all three OFF points and fires at the hard ON point. THE
INSTRUMENT'S WITNESS at the leaf level (the JSON's
"hard_on_points_no_clean_leaf: [1000]/[10000]" datum; the WITNESS
verdicts of the depth/w2 rows' uncoverability breaks). -/
theorem leafSpace4_notclean :
    (leafSpace4.all (fun g => offCert4.any (fun a => midEvalR g a)
                            || !(midEvalR g on4))) = true := by decide

theorem leafSpace5_notclean :
    (leafSpace5.all (fun g => offCert5.any (fun a => midEvalR g a)
                            || !(midEvalR g on5))) = true := by decide''')

# ============================================================== SECTION 3
S('''
/-! ### 3. THE DEPTH RECEIPTS' CONSUMPTION (the emitted depth windows:
n=4 and n=5, s=4 and s=5 — the per-window theorems) -/

/-- **THE WINDOW (n=4, s=4) — THE NO-ADMISSIBLE-CIRCUIT WITNESS (PROVEN):
** no ≤4-gate circuit built from the emitted n=4 leaf space is silent at
all three OFF cert points and fires at the hard ON point 1000 — the
emitted class data (`leafSpace4`, 70 leaves) + the hard ON point's
uncoverability, kernel-checked (`leafSpace4_notclean`'s decide). THE
HONEST SCOPE: the emitted class (the ≤2-wire leaf space); the proof is
budget-independent (the gate bound rides for parity with the emitted
rung). -/
theorem depth_witness_4_4 (c : Ac0Dag) (hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace4 c)
    (hsil : ∀ a ∈ offCert4, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4 offCert4 on4 leafSpace4_notclean c hleaf hsil

/-- **THE WINDOW (n=4, s=5):** the same witness at the ≤5-gate budget —
the emitted rung s=5 (the closure census's 4154-word class; the strata
70/748/2360/880/96 are data-side, cross-checked against the JSON). -/
theorem depth_witness_4_5 (c : Ac0Dag) (hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace4 c)
    (hsil : ∀ a ∈ offCert4, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4 offCert4 on4 leafSpace4_notclean c hleaf hsil

/-- **THE WINDOW (n=5, s=4):** the witness at the n=5 window's ≤4-gate
budget — the hard ON point 10000, the OFF cert {00000, 10100, 11000}. -/
theorem depth_witness_5_4 (c : Ac0Dag) (hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace5 c)
    (hsil : ∀ a ∈ offCert5, evalDag c a = false) : evalDag c on5 = false :=
  class_witness leafSpace5 offCert5 on5 leafSpace5_notclean c hleaf hsil

/-- **THE WINDOW (n=5, s=5):** the witness at the n=5 window's ≤5-gate
budget (the closure census's 181724-word class; the sampled stratum
FLAG: the s=3 support-w3 level is sampled in the JSON — but the DEPTH
levels at n=5 are all exact, so this rung's class is class-exact). -/
theorem depth_witness_5_5 (c : Ac0Dag) (hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace5 c)
    (hsil : ∀ a ∈ offCert5, evalDag c a = false) : evalDag c on5 = false :=
  class_witness leafSpace5 offCert5 on5 leafSpace5_notclean c hleaf hsil

/-- **THE OR-FUNCTION FORMS (the class-exact level, budget-free):** the
same datum for any leaf-list over the emitted spaces — B5V's
`OrFnDatum`-shape at the emitted leaf space (no budget bound at all:
the datum is the leaf space's, not the budget's). -/
theorem depth_datum_4 (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ leafSpace4)
    (hsil : ∀ a ∈ offCert4, orEvalR L a = false) : orEvalR L on4 = false :=
  no_clean_datum leafSpace4 offCert4 on4 leafSpace4_notclean L hsub hsil

theorem depth_datum_5 (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ leafSpace5)
    (hsil : ∀ a ∈ offCert5, orEvalR L a = false) : orEvalR L on5 = false :=
  no_clean_datum leafSpace5 offCert5 on5 leafSpace5_notclean L hsub hsil

/-- **THE VACUITY COROLLARIES (instrument-faithful, the F-A3 rule):** at
the emitted DEPTH certs, the class's cert-correct set is EMPTY — no
≤4-gate (resp. ≤5-gate) circuit built from the emitted leaf space is
correct on all six cert points. The hard ON point cannot join the cert
as an err. Banked VACUOUS, never as a supply datum. -/
theorem depth_dead_4_4 (c : Ac0Dag) (hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace4 c)
    (hcor : ∀ a ∈ cert4, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace4 offCert4 on4 cert4 leafSpace4_notclean c hleaf hcor
    offCert4_mem_cert4 on4_mem_cert4 hsat_off4 sat4_1000

theorem depth_dead_4_5 (c : Ac0Dag) (hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace4 c)
    (hcor : ∀ a ∈ cert4, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace4 offCert4 on4 cert4 leafSpace4_notclean c hleaf hcor
    offCert4_mem_cert4 on4_mem_cert4 hsat_off4 sat4_1000

theorem depth_dead_5_4 (c : Ac0Dag) (hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace5 c)
    (hcor : ∀ a ∈ cert5, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace5 offCert5 on5 cert5 leafSpace5_notclean c hleaf hcor
    offCert5_mem_cert5 on5_mem_cert5 hsat_off5 sat5_10000

theorem depth_dead_5_5 (c : Ac0Dag) (hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace5 c)
    (hcor : ∀ a ∈ cert5, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace5 offCert5 on5 cert5 leafSpace5_notclean c hleaf hcor
    offCert5_mem_cert5 on5_mem_cert5 hsat_off5 sat5_10000

/-! ### 3b. THE CLASS-EXACT CORRESPONDENCE (B5V's
`dag_fn_class_exact` shape, at the emitted leaf space and the ≤5
budget — both directions kernel-checked machinery, the padding closure
banked) -/

/-- The padded gates' membership (the dead leaves are
`cutEx_false`-shaped and the banked constant-false rep heads the emitted
lists). -/
theorem padTail_mem (g : DagGate) : ∀ (k : Nat) (G : DagGate),
    G ∈ padTail g k → G = g := by
  intro k
  induction k with
  | zero => intro G hG; simp [padTail] at hG
  | succ m ih =>
    intro G hG
    show G ∈ g :: padTail g m at hG
    rcases List.mem_cons.mp hG with rfl | hG'
    · rfl
    · exact ih G hG'

theorem padGates_gates_mem (L : List MidRich) (s : Nat)
    (hsub : ∀ g ∈ L, g ∈ leafSpace4) :
    ∀ G ∈ padGates L s, ∃ g, G = DagGate.leaf g ∧ g ∈ leafSpace4 := by
  intro G hG
  rcases List.mem_append.mp hG with hG | hG
  · obtain ⟨g, hgl, hGe⟩ := List.mem_map.mp hG
    exact ⟨g, hGe.symm, hsub g hgl⟩
  · have hEq : G = DagGate.leaf cutEx_false := padTail_mem _ _ hG
    exact ⟨cutEx_false, hEq.symm, cutEx_false_mem4⟩

/-- **THE CLASS-EXACT CORRESPONDENCE AT n=4 (PROVEN — the both-directions
form):** the silent-at-OFF-firing-at-ON circuits over the emitted leaf
space (≤5 gates) ARE EXACTLY the silent-at-OFF-firing-at-ON leaf-lists
over the emitted space (≤5 leaves): (⇒) the function identity + the
reachable-leaf count bound; (⇐) the padding closure (the dead leaves are
the banked constant-false rep, IN the emitted space). -/
theorem depth_fn_exact4 :
    (∃ c : Ac0Dag, dagSize c ≤ 5 ∧ GatesIn leafSpace4 c ∧
      (∀ a ∈ offCert4, evalDag c a = false) ∧ evalDag c on4 = true) ↔
    (∃ L : List MidRich, L.length ≤ 5 ∧ (∀ g ∈ L, g ∈ leafSpace4) ∧
      (∀ a ∈ offCert4, orEvalR L a = false) ∧ orEvalR L on4 = true) := by
  constructor
  · rintro ⟨c, hsize, hleaf, hsil, hfire⟩
    have hsub : ∀ g ∈ reachLeafList c, g ∈ leafSpace4 := by
      intro g hg
      obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
      have hmem' : atIdx c.gates k ∈ c.gates := atIdx_mem_bridge c.gates k hklt
      rw [hkG] at hmem'
      rcases hleaf _ hmem' with ⟨g', hGr, hgl⟩
      rw [DagGate.leaf.inj hGr]
      exact hgl
    refine ⟨reachLeafList c, ?_, hsub, ?_, ?_⟩
    · have h1 := reachLeafList_length c
      omega
    · intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    · rw [← dag_function_identity c on4]
      exact hfire
  · rintro ⟨L, hL, hsub, hsil, hfire⟩
    refine ⟨padDag L 4 hL, by rw [padGates_length L 4 hL]; omega,
      padGates_gates_mem L 4 hsub, ?_, ?_⟩
    · intro a ha
      rw [padDag_eval L 4 hL a]
      exact hsil a ha
    · rw [padDag_eval L 4 hL on4]
      exact hfire

/-- **THE CLASS-EXACT CORRESPONDENCE AT n=5** (the same form at the
emitted n=5 leaf space). -/
theorem depth_fn_exact5 :
    (∃ c : Ac0Dag, dagSize c ≤ 5 ∧ GatesIn leafSpace5 c ∧
      (∀ a ∈ offCert5, evalDag c a = false) ∧ evalDag c on5 = true) ↔
    (∃ L : List MidRich, L.length ≤ 5 ∧ (∀ g ∈ L, g ∈ leafSpace5) ∧
      (∀ a ∈ offCert5, orEvalR L a = false) ∧ orEvalR L on5 = true) := by
  constructor
  · rintro ⟨c, hsize, hleaf, hsil, hfire⟩
    have hsub : ∀ g ∈ reachLeafList c, g ∈ leafSpace5 := by
      intro g hg
      obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
      have hmem' : atIdx c.gates k ∈ c.gates := atIdx_mem_bridge c.gates k hklt
      rw [hkG] at hmem'
      rcases hleaf _ hmem' with ⟨g', hGr, hgl⟩
      rw [DagGate.leaf.inj hGr]
      exact hgl
    refine ⟨reachLeafList c, ?_, hsub, ?_, ?_⟩
    · have h1 := reachLeafList_length c
      omega
    · intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    · rw [← dag_function_identity c on5]
      exact hfire
  · rintro ⟨L, hL, hsub5, hsil, hfire⟩
    have hsub : ∀ g ∈ L, g ∈ leafSpace5 := hsub5
    have hdead : cutEx_false ∈ leafSpace5 := cutEx_false_mem5
    have hmem : ∀ G ∈ padGates L 4, ∃ g, G = DagGate.leaf g ∧ g ∈ leafSpace5 := by
      intro G hG
      rcases List.mem_append.mp hG with hG | hG
      · obtain ⟨g, hgl, hGe⟩ := List.mem_map.mp hG
        exact ⟨g, hGe.symm, hsub g hgl⟩
      · have hEq : G = DagGate.leaf cutEx_false := padTail_mem _ _ hG
        exact ⟨cutEx_false, hEq.symm, hdead⟩
    refine ⟨padDag L 4 hL, by rw [padGates_length L 4 hL]; omega, hmem, ?_, ?_⟩
    · intro a ha
      rw [padDag_eval L 4 hL a]
      exact hsil a ha
    · rw [padDag_eval L 4 hL on5]
      exact hfire''')

# ============================================================== SECTION 4
S('''
/-! ### 4. THE NOTREF ABSORPTION (the emitted s≤3 windows: the DagGateN
class's word set EQUALS the DagGate class's word set — the word identity
kernel-checked by the finite enumeration, and the structural reading
banked as theorems) -/

/-- **THE EMITTED WORD LISTS at n=4** (sorted, deduped: the positive-only
DagGate class's words at s≤3 — the closure census's 3178-word class — and
the notref DagGateN class's words at s≤3 — the exhaustive (P, C, outs)
census's 3178 words; both regenerated with the instrument's own
constructions and cross-checked against the JSON's counts: forms 424515,
words 3178 = 3178, notref-in-minrep 0, notref-only 0). The words are the
functions' masks (bit k = fires at `bitsOf 4 k`, MSB-first). -/
''' + nat_list('posWords4', D['posWords4']) + '''

''' + nat_list('nrWords4', D['nrWords4']) + '''

/-- **THE WORD-SET IDENTITY AT n=4 (PROVEN — the absorption datum,
kernel-checked):** the notref class's word list IS the positive class's
word list — every notref-including canonical form's function is realized
by a positive-only form and vice versa, at the level of the emitted
masks (3,178 = 3,178). -/
theorem words4_id : nrWords4 = posWords4 := by decide

theorem posWords4_len : posWords4.length = 3178 := by decide

theorem nrWords4_len : nrWords4.length = 3178 := by decide

/-- **THE EMITTED WORD LISTS at n=5** (the same, at the 32-input window:
23,564 = 23,564; forms 1,701,560; zero notref-in-minrep, zero
notref-only). -/
''' + nat_list('posWords5', D['posWords5']) + '''

''' + nat_list('nrWords5', D['nrWords5']) + '''

/-- **THE WORD-SET IDENTITY AT n=5 (PROVEN — the absorption datum,
kernel-checked).** -/
theorem words5_id : nrWords5 = posWords5 := by decide

theorem posWords5_len : posWords5.length = 23564 := by decide

theorem nrWords5_len : nrWords5.length = 23564 := by decide

/-! ### 4b. THE STRUCTURAL READING, AS THEOREMS -/

/-- **THE CANONICAL NOTREF FORM** (the instrument's (P, C, outs) model,
in Lean): `P` = the leaf gates, `C` = the notref targets (positions
within `P` — the DagWfN strictly-earlier discipline at the canonical
level), `outs` = the selected gates (indices into `P ++ C`). -/
structure CanonN where
  P : List MidRich
  C : List Nat
  hC : ∀ t ∈ C, t < P.length
  outs : List Nat
  houtb : ∀ j ∈ outs, j < P.length + C.length

/-- The canonical form's word function: the OR over `outs` of the atom
values — a leaf's eval for the first `P.length` indices, the NEGATED
leaf's eval for a notref index (the `getD` fallbacks are junk: the
side conditions pin the indices in range; the absorption theorem below
carries the same `getD` shape, so the equality is definitional). -/
def canonEval (fm : CanonN) (a : List Bool) : Bool :=
  fm.outs.any (fun j =>
    if h : j < fm.P.length then midEvalR (fm.P.getD j cutEx_false) a
    else !(midEvalR (fm.P.getD (fm.C.getD (j - fm.P.length) 0) cutEx_false) a))

/-- **THE CANONICAL-FORM ABSORPTION (PROVEN — the notref absorption's
structural nucleus):** every canonical notref form's function is
realized by a POSITIVE-ONLY leaf list of exactly the same length — each
selected notref atom becomes the FLIPPED leaf (`flipLeaf`, same wires:
`flipLeaf_eval`), each selected leaf atom stays itself. The support is
preserved member-for-member. -/
theorem canonN_absorbed (fm : CanonN) :
    ∃ L : List MidRich, L.length = fm.outs.length ∧
      (∀ g ∈ L, ∃ p ∈ fm.P, g.wires = p.wires) ∧
      (∀ a : List Bool, orEvalR L a = canonEval fm a) := by
  refine ⟨fm.outs.map (fun j =>
    if h : j < fm.P.length then fm.P.getD j cutEx_false
    else flipLeaf (fm.P.getD (fm.C.getD (j - fm.P.length) 0) cutEx_false)),
    ?_, ?_, ?_⟩
  · rw [List.length_map]
  · intro g hG
    obtain ⟨j, hj, hGe⟩ := List.mem_map.mp hG
    by_cases hjp : j < fm.P.length
    · refine ⟨fm.P.getD j cutEx_false, ?_, ?_⟩
      · have hmem := getD_mem_of_lt fm.P cutEx_false j hjp
        exact ⟨_, hmem, rfl⟩
      · rfl
    · refine ⟨fm.P.getD (fm.C.getD (j - fm.P.length) 0) cutEx_false, ?_, ?_⟩
      · have hjlt : j < fm.P.length + fm.C.length := fm.houtb j hj
        have hsub : j - fm.P.length < fm.C.length := by omega
        have hc := getD_mem_of_lt fm.C 0 (j - fm.P.length) hsub
        have htp := fm.hC _ hc
        exact ⟨_, getD_mem_of_lt fm.P cutEx_false _ htp, rfl⟩
      · rfl
  · intro a
    have hfun : ∀ j : Nat,
        midEvalR (if h : j < fm.P.length then fm.P.getD j cutEx_false
                  else flipLeaf (fm.P.getD (fm.C.getD (j - fm.P.length) 0)
                    cutEx_false)) a
          = if h : j < fm.P.length then midEvalR (fm.P.getD j cutEx_false) a
            else !(midEvalR (fm.P.getD (fm.C.getD (j - fm.P.length) 0)
              cutEx_false) a) := by
      intro j
      by_cases hjp : j < fm.P.length
      · simp only [hjp, dite_true]
      · simp only [hjp, dite_false, flipLeaf_eval]
    have : (fm.outs.map (fun j =>
        if h : j < fm.P.length then fm.P.getD j cutEx_false
        else flipLeaf (fm.P.getD (fm.C.getD (j - fm.P.length) 0) cutEx_false))).any
          (fun g => midEvalR g a)
      = fm.outs.any (fun j =>
        if h : j < fm.P.length then midEvalR (fm.P.getD j cutEx_false) a
        else !(midEvalR (fm.P.getD (fm.C.getD (j - fm.P.length) 0) cutEx_false) a)) := by
      rw [any_mapP]
      exact congrArg fm.outs.any (funext hfun)
    exact this

/-- **THE RUNG-3 ABSORPTION (the emitted notref rung, s≤3):** every
canonical form of cost ≤3 over ≤2-wire leaves is absorbed into a
positive-only leaf list of ≤3 leaves, all of the SAME ≤2 support, with
the same function — the notref adds NOTHING at the emitted rung (the
word-set identity's structural reading; the full circuit-level
canonicalization — every Ac0DagN circuit reducing to a canonical form,
the ref/notref-chain collapse — is data-side, per the ledger). -/
theorem canonN_absorbed_rung3 (fm : CanonN)
    (hs : fm.P.length + fm.C.length ≤ 3)
    (hsupp : ∀ p ∈ fm.P, p.wires.length ≤ 2) :
    ∃ L : List MidRich, L.length ≤ 3 ∧ (∀ g ∈ L, g.wires.length ≤ 2) ∧
      (∀ a : List Bool, orEvalR L a = canonEval fm a) := by
  obtain ⟨L, hlen, hsup, hfun⟩ := canonN_absorbed fm
  refine ⟨L, ?_, ?_, hfun⟩
  · have : L.length = fm.outs.length := hlen
    omega
  · intro g hG
    obtain ⟨p, hpP, hw⟩ := hsup g hG
    rw [hw]
    exact hsupp p hpP

/-- **THE EMBEDDING (PROVEN — the absorption's trivial direction, at the
circuit level):** every DagGate circuit embeds into Ac0DagN with the
SAME function and the SAME size — the positive class is a subclass of
the notref class (the notref gates are optional). -/
def embedGate : DagGate → DagGateN
  | .leaf g => .leaf g
  | .ref j => .ref j

theorem dagGateValN_embed (G : DagGate) (a : List Bool) (f : Nat → Bool) :
    dagGateValN (embedGate G) a f = dagGateVal G a f := by
  cases G <;> rfl

theorem lookupN_embed (a : List Bool) :
    ∀ (gs : List DagGate) (off : Nat) (f : Nat → Bool),
      dagLookupN a (gs.map embedGate) off f = dagLookup a gs off f := by
  intro gs
  induction gs with
  | nil => intro off f; rfl
  | cons G gs' ih =>
    intro off f
    rw [dagLookupN_cons, dagLookup_cons, dagGateValN_embed]
    exact ih (off + 1) (updF f off (dagGateVal G a f))

/-- The embedded circuit (the gates mapped leaf-to-leaf, ref-to-ref; the
outs unchanged). -/
def embedDag (c : Ac0Dag) : Ac0DagN where
  gates := c.gates.map embedGate
  outs := c.outs
  houtb := by
    intro j hj
    rw [List.length_map]
    exact c.houtb j hj
  hwf := by
    intro i hi j hj
    have him := atIdx_mapP embedGate c.gates i hi
    rw [him] at hj
    cases hG : atIdx c.gates i with
    | leaf g => exact DagGateN.noConfusion hj
    | ref k =>
      have : k = j := by injection hj with h; exact h.symm
      rw [← this]
      exact c.hwf i hi k hG

theorem evalDagN_embed (c : Ac0Dag) (a : List Bool) :
    evalDagN (embedDag c) a = evalDag c a := by
  show c.outs.any (fun j => dagValOfN a (c.gates.map embedGate) j)
      = c.outs.any (fun j => dagValOf a c.gates j)
  refine congrArg c.outs.any (funext fun j => ?_)
  have hjb : j < c.gates.length := c.houtb j (by
    show j ∈ c.outs
    exact List.mem_cons_self ..)
  unfold dagValOfN dagValOf
  rw [atIdx_mapP embedGate c.gates j hjb,
      lookupN_embed a c.gates 0 (fun _ => false),
      dagGateValN_embed]

theorem pos_embeds_N (c : Ac0Dag) :
    ∃ c' : Ac0DagN, dagSizeN c' = dagSize c ∧
      ∀ a : List Bool, evalDagN c' a = evalDag c a :=
    ⟨embedDag c, by
      show (c.gates.map embedGate).length = c.gates.length
      rw [List.length_map], evalDagN_embed c⟩

/-! ### 4c. THE ATOM CHECKS (the finite form of the structural reason) -/

/-- **THE EMITTED LEAF MASKS at n=4** (bit k = fires at `bitsOf 4 k`;
the same order as `leafSpace4`). -/
''' + nat_list('leafMasks4', D['leafMasks4']) + '''

/-- **THE EMITTED LEAF MASKS at n=5** (bit k = fires at `bitsOf 5 k`;
the same order as `leafSpace5`). -/
''' + nat_list('leafMasks5', D['leafMasks5']) + '''

/-- **THE MASK AGREEMENT (kernel-checked):** the emitted MidRich leaf
space and the emitted mask list agree member-for-member (the emitted
leaf i's mask is `leafMasks4`/`leafMasks5` at i) — the two emissions are
ONE datum. -/
theorem leafMasks4_agree :
    (leafSpace4.zip leafMasks4).all (fun p => maskOf 4 p.1 == p.2) = true
  := by decide

theorem leafMasks5_agree :
    (leafSpace5.zip leafMasks5).all (fun p => maskOf 5 p.1 == p.2) = true
  := by decide

/-- **THE FLIP-MASK CHECK (kernel-checked):** the flipped leaf's mask is
the complement mask, member-for-member over the emitted spaces — the
flip lemma's mask-level form. -/
theorem flipMask4 :
    (leafSpace4.zip leafMasks4).all
      (fun p => maskOf 4 (flipLeaf p.1) == comp16 p.2) = true := by decide

theorem flipMask5 :
    (leafSpace5.zip leafMasks5).all
      (fun p => maskOf 5 (flipLeaf p.1) == comp32 p.2) = true := by decide

/-- **THE ATOM CHECK (kernel-checked — the structural reason's finite
form):** every emitted leaf's COMPLEMENT mask is itself an emitted leaf
mask. This is exactly why the notref adds no word: within the banked
≤2-wire leaf space, the complement of a ≤2-wire function is a ≤2-wire
function (the flipped truth table on the same wires), so every
notref-including form's atoms are positive-only atoms. -/
theorem leafMasks4_comp :
    (leafMasks4.all (fun m => leafMasks4.elem (comp16 m))) = true := by decide

theorem leafMasks5_comp :
    (leafMasks5.all (fun m => leafMasks5.elem (comp32 m))) = true := by decide

theorem leafMasks4_comp_mem (m : Nat) (hm : m ∈ leafMasks4) :
    comp16 m ∈ leafMasks4 :=
  List.mem_of_elem_eq_true (allP_forall leafMasks4_comp m hm)

theorem leafMasks5_comp_mem (m : Nat) (hm : m ∈ leafMasks5) :
    comp32 m ∈ leafMasks5 :=
  List.mem_of_elem_eq_true (allP_forall leafMasks5_comp m hm)

/-! ### 4d. THE WINDOW PACKAGING (the absorption's per-window form) -/

/-- **THE NOTREF ABSORPTION AT n=4 (PROVEN — the deliverable's form):**
the word-set identity (kernel-checked) + the rung-3 canonical-form
absorption + the circuit-level embedding — the DagGateN class's
function-set EQUALS the DagGate class's function-set at the emitted
(n=4, s≤3) window, at the class level. -/
theorem notref_absorption_4 :
    (nrWords4 = posWords4) ∧ posWords4.length = 3178 ∧
      nrWords4.length = 3178 ∧
      (∀ fm : CanonN, fm.P.length + fm.C.length ≤ 3 →
          (∀ p ∈ fm.P, p.wires.length ≤ 2) →
          ∃ L : List MidRich, L.length ≤ 3 ∧
            (∀ g ∈ L, g.wires.length ≤ 2) ∧
            (∀ a : List Bool, orEvalR L a = canonEval fm a)) ∧
      (∀ c : Ac0Dag, ∃ c' : Ac0DagN, dagSizeN c' = dagSize c ∧
        ∀ a : List Bool, evalDagN c' a = evalDag c a) :=
  ⟨words4_id, posWords4_len, nrWords4_len,
    fun fm hs hsupp => canonN_absorbed_rung3 fm hs hsupp, pos_embeds_N⟩

/-- **THE NOTREF ABSORPTION AT n=5** (the same form at the emitted
(n=5, s≤3) window). -/
theorem notref_absorption_5 :
    (nrWords5 = posWords5) ∧ posWords5.length = 23564 ∧
      nrWords5.length = 23564 ∧
      (∀ fm : CanonN, fm.P.length + fm.C.length ≤ 3 →
          (∀ p ∈ fm.P, p.wires.length ≤ 2) →
          ∃ L : List MidRich, L.length ≤ 3 ∧
            (∀ g ∈ L, g.wires.length ≤ 2) ∧
            (∀ a : List Bool, orEvalR L a = canonEval fm a)) ∧
      (∀ c : Ac0Dag, ∃ c' : Ac0DagN, dagSizeN c' = dagSize c ∧
        ∀ a : List Bool, evalDagN c' a = evalDag c a) :=
  ⟨words5_id, posWords5_len, nrWords5_len,
    fun fm hs hsupp => canonN_absorbed_rung3 fm hs hsupp, pos_embeds_N⟩''')

# ============================================================== SECTION 5
ex_gate = gate_lit([0, 1, 2], (False, False, True, True, True, False, False, False))
S('''
/-! ### 5. THE W=3 COLLAPSE EXHIBIT (piece 4's banked negative, at n=5)
-/

/-- **THE EXHIBIT LEAF (Lean literals, verbatim from the JSON's collapse
row):** the support-3 leaf, wires [0,1,2], truth table with rows 2,3,4
true (MSB-first over [0,1,2]) — the banked rep's fired-set IS the whole
T-table's ON set at n=5 (the li=158 leaf of the w=3 leaf space). -/
def exLeaf5 : MidRich := ''' + ex_gate + '''

/-- **THE EXHIBIT CIRCUIT:** ONE gate (the exhibit leaf), designated as
the single output — a size-1 Ac0Dag circuit in the emitted w=3 class. -/
def ex5 : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf exLeaf5] [0]
    (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · omega
      · simp at hj')
    (by
      intro i hi j hj
      have hi0 : i = 0 := by
        have hz : i < ([DagGate.leaf exLeaf5] : List DagGate).length := hi
        simp [List.length_cons] at hz
        omega
      subst hi0
      rw [show atIdx [DagGate.leaf exLeaf5] 0 = DagGate.leaf exLeaf5 from rfl]
        at hj
      exact DagGate.noConfusion hj)

/-- The exhibit's size and support pins. -/
theorem ex5_size : dagSize ex5 = 1 := rfl

theorem ex5_w3 : exLeaf5.wires.length = 3 := rfl

theorem ex5_wires5 : ∀ i ∈ exLeaf5.wires, i < 5 := by
  intro i hi
  have hi2 : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp [exLeaf5, G3] at hi
    exact hi
  omega

/-- **THE FULL-CORRECTNESS CHECK (kernel-checked over the finite
window):** at ALL 32 width-5 inputs, the exhibit's eval EQUALS
`satOfBits` — the instrument's COLLAPSE condition (the cover's predicted
OR errs NOWHERE: `errs` is empty). The falsifier, as a theorem. -/
theorem ex5_full :
    (B5J.inputsList 5).all (fun a => evalDag ex5 a == satOfBits a) = true
  := by decide

/-- **THE FULL-CORRECTNESS, ∀-FORM (the falsifier's statement):** the
exhibit is a FULL-CORRECT SAT_5 circuit — correct at every width-5
input (B5J's enumeration completeness lifts the finite check). -/
theorem ex5_correct (a : List Bool) (ha : a.length = 5) :
    evalDag ex5 a = satOfBits a := by
  have hm : a ∈ B5J.inputsList 5 := B5J.mem_inputsList 5 a ha
  have h := allP_forall ex5_full a hm
  exact beq_iff_eq.mp h

/-- **THE FALSIFIER'S KILL (the `dichotomy_half_dies` precedent):** the
errs set is EMPTY — there is NO width-5 point at which the exhibit errs,
so no err-frac datum can exist against it at THIS window: the resistance
loop dies with nothing to grow A by (the instrument's COLLAPSE break). -/
theorem ex5_no_errs :
    ¬ ∃ a : List Bool, a.length = 5 ∧ evalDag ex5 a ≠ satOfBits a := by
  rintro ⟨a, ha, hne⟩
  exact absurd (ex5_correct a ha) hne

/-- **THE COVERAGE (kernel-checked):** the exhibit FIRES at every ON
point of the window — coverage rides the full-correctness (satOfBits
true ⟹ eval true), consumed here against the emitted w=3 rung cert's ON
points. -/
theorem ex5_cert (a : List Bool) (ha : a ∈ cert5w3) :
    evalDag ex5 a = satOfBits a := by
  refine ex5_correct a ?_
  rcases List.mem_cons.mp ha with rfl | ha
  · rfl
  · rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · rcases List.mem_cons.mp ha with rfl | ha
        · rfl
        · rcases List.mem_cons.mp ha with rfl | ha
          · rfl
          · simp at ha

/-- **THE W=3 COLLAPSE EXHIBIT, PACKAGED (PROVEN):** the size-1
circuit's facts — one gate, ≤3-wire support, in-window wires,
full-correct on the whole window, correct on the rung cert, errs
nowhere. THE HONEST SCOPE: THIS window (n=5); the counterexample is
banked as the negative it is (the w=3 fragment's datum COLLAPSES here). -/
theorem collapse_exhibit5 :
    dagSize ex5 = 1 ∧ ex5.gates.length = 1 ∧ exLeaf5.wires.length = 3 ∧
      (∀ i ∈ exLeaf5.wires, i < 5) ∧
      (∀ a : List Bool, a.length = 5 → evalDag ex5 a = satOfBits a) ∧
      (∀ a ∈ cert5w3, evalDag ex5 a = satOfBits a) ∧
      ¬ ∃ a : List Bool, a.length = 5 ∧ evalDag ex5 a ≠ satOfBits a :=
  ⟨rfl, rfl, rfl, ex5_wires5, ex5_correct, ex5_cert, ex5_no_errs⟩

/-! ### 5b. THE TRANSPORT BOUNDARY (the w-dependence, kernel-checked on
the other sides) -/

/-- **THE EMITTED w=3 LEAF SPACE at n=4** (the support-3 fragment's leaf
space, deduped by fired-set: 942 leaves, the closure census's own
order). -/
''' + leaf_space('leafSpace4w3', D['leaves4w3']) + '''

theorem leafSpace4w3_len : leafSpace4w3.length = 942 := by decide

/-- **THE n=4 w=3 UNCOVERABILITY CHECK (kernel-checked):** at the
SUPPORT-w3 s≥2 rung cert's six OFF points (the w=3 loop's own cert,
verbatim from the JSON), NO ≤3-wire leaf is silent at all six OFF points
and fires at the hard ON point 1000 — the WITNESS mechanism at n=4 w=3,
the same mechanism as the depth receipts. -/
theorem leafSpace4w3_notclean :
    (leafSpace4w3.all (fun g => offCert4w3.any (fun a => midEvalR g a)
                            || !(midEvalR g on4))) = true := by decide

/-- **THE WINDOW (n=4, w=3, s=2):** the witness at the w=3 fragment's
≤2-gate budget over the emitted w=3 leaf space (the JSON's s=2 row). -/
theorem w3_witness_4_2 (c : Ac0Dag) (hsize : dagSize c ≤ 2)
    (hleaf : GatesIn leafSpace4w3 c)
    (hsil : ∀ a ∈ offCert4w3, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4w3 offCert4w3 on4 leafSpace4w3_notclean c hleaf hsil

/-- **THE WINDOW (n=4, w=3, s=3):** the witness at the ≤3-gate budget
(the JSON's s=3 row). -/
theorem w3_witness_4_3 (c : Ac0Dag) (hsize : dagSize c ≤ 3)
    (hleaf : GatesIn leafSpace4w3 c)
    (hsil : ∀ a ∈ offCert4w3, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4w3 offCert4w3 on4 leafSpace4w3_notclean c hleaf hsil

/-- **THE OR-FUNCTION FORM at n=4 w=3** (budget-free, as at the depth
windows). -/
theorem w3_datum_4 (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ leafSpace4w3)
    (hsil : ∀ a ∈ offCert4w3, orEvalR L a = false) : orEvalR L on4 = false :=
  no_clean_datum leafSpace4w3 offCert4w3 on4 leafSpace4w3_notclean L hsub hsil''')

# ============================================================== SECTION 6
S('''
/-! ### 6. THE PACKAGED CONJUNCTION (the deliverable's summary form) -/

/-- **THE BLOCK5X PACKAGE (PROVEN — every conjunct a named theorem):**
the depth witnesses at the four emitted rungs (circuit level, the two
windows × the two budgets), the OR-function data at the three emitted
leaf spaces, the class-exact correspondences, the notref absorption at
both windows, and the w=3 collapse exhibit — the frontier's pieces 2-4
receipts, kernel-checked. -/
theorem block5x_packaged :
    (∀ c : Ac0Dag, dagSize c ≤ 4 → GatesIn leafSpace4 c →
        (∀ a ∈ offCert4, evalDag c a = false) → evalDag c on4 = false) ∧
    (∀ c : Ac0Dag, dagSize c ≤ 5 → GatesIn leafSpace4 c →
        (∀ a ∈ offCert4, evalDag c a = false) → evalDag c on4 = false) ∧
    (∀ c : Ac0Dag, dagSize c ≤ 4 → GatesIn leafSpace5 c →
        (∀ a ∈ offCert5, evalDag c a = false) → evalDag c on5 = false) ∧
    (∀ c : Ac0Dag, dagSize c ≤ 5 → GatesIn leafSpace5 c →
        (∀ a ∈ offCert5, evalDag c a = false) → evalDag c on5 = false) ∧
    (∀ L : List MidRich, (∀ g ∈ L, g ∈ leafSpace4) →
        (∀ a ∈ offCert4, orEvalR L a = false) → orEvalR L on4 = false) ∧
    (∀ L : List MidRich, (∀ g ∈ L, g ∈ leafSpace5) →
        (∀ a ∈ offCert5, orEvalR L a = false) → orEvalR L on5 = false) ∧
    (∀ L : List MidRich, (∀ g ∈ L, g ∈ leafSpace4w3) →
        (∀ a ∈ offCert4w3, orEvalR L a = false) → orEvalR L on4 = false) ∧
    (∀ c : Ac0Dag, dagSize c ≤ 2 → GatesIn leafSpace4w3 c →
        (∀ a ∈ offCert4w3, evalDag c a = false) → evalDag c on4 = false) ∧
    (∀ c : Ac0Dag, dagSize c ≤ 3 → GatesIn leafSpace4w3 c →
        (∀ a ∈ offCert4w3, evalDag c a = false) → evalDag c on4 = false) ∧
    (nrWords4 = posWords4) ∧ (nrWords5 = posWords5) ∧
    ((B5J.inputsList 5).all (fun a => evalDag ex5 a == satOfBits a)) = true ∧
    (∀ a : List Bool, a.length = 5 → evalDag ex5 a = satOfBits a) :=
  ⟨fun c h hl hs => depth_witness_4_4 c h hl hs,
    fun c h hl hs => depth_witness_4_5 c h hl hs,
    fun c h hl hs => depth_witness_5_4 c h hl hs,
    fun c h hl hs => depth_witness_5_5 c h hl hs,
    depth_datum_4, depth_datum_5, w3_datum_4,
    fun c h hl hs => w3_witness_4_2 c h hl hs,
    fun c h hl hs => w3_witness_4_3 c h hl hs,
    words4_id, words5_id, ex5_full,
    fun a ha => ex5_correct a ha⟩

/-! ### 7. THE HONESTY LEDGER (what closed, what is named, what stays
open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE SAT PINS: the twelve emitted cert points' `satOfBits` values
  (kernel-checked; the Lean head and the instrument's T-table AGREE at
  both windows — verified data-side at all 16/32 inputs and banked here
  at the cert points);
- THE EMITTED CLASS DATA: `leafSpace4` (70), `leafSpace5` (112),
  `leafSpace4w3` (942) — the banked ≤w-wire leaf spaces, deduped by
  fired-set, the closure census's own order, the constant-false rep
  heading each list; the counts verbatim from the JSON's class_builds;
- THE DEPTH RECEIPTS (piece 2): the no-admissible-circuit WITNESS at the
  four emitted depth windows (n=4/5 × s=4/5) at BOTH the circuit level
  (`depth_witness_*`, via the identity's reduction to the reachable
  leaves) and the OR-function level (`depth_datum_*`); the hard ON
  point's uncoverability kernel-checked over the emitted leaf class
  (`leafSpace4_notclean`/`leafSpace5_notclean`); the instrument-faithful
  vacuity corollaries (`depth_dead_*` — the cert-correct class is EMPTY
  at the emitted certs, banked VACUOUS per F-A3, never as a supply
  datum); the class-exact correspondences (`depth_fn_exact4/5` — both
  directions, the padding closure's dead leaves IN the emitted space);
- THE NOTREF ABSORPTION (piece 3): the word-set identity at both
  windows, kernel-checked by the finite enumeration (`words4_id`
  3,178 = 3,178; `words5_id` 23,564 = 23,564; the emitted lists
  regenerated with the instrument's own constructions — the closure
  census and the exhaustive (P,C,outs) census — and cross-checked
  against the JSON's counts: forms 424515/1,701,560, notref-in-minrep 0,
  notref-only 0); the structural reading AS THEOREMS: the flip lemma
  (`flipLeaf_eval`), the canonical-form absorption (`canonN_absorbed`,
  `canonN_absorbed_rung3`), the embedding (`pos_embeds_N`); the atom
  checks (every emitted leaf's complement mask IS an emitted leaf mask,
  kernel-checked — the structural reason's finite form);
- THE W=3 COLLAPSE EXHIBIT (piece 4's banked negative): the size-1
  support-3 leaf circuit (`ex5`) realizing a FULL-CORRECT SAT_5 circuit,
  kernel-checked over all 32 inputs (`ex5_full`, `ex5_correct`,
  `ex5_cert`) with the falsifier's kill (`ex5_no_errs` — the errs set is
  empty); packaged as `collapse_exhibit5`;
- THE TRANSPORT BOUNDARY's other sides: the n=4 w=3 uncoverability
  witness at the s≥2 rung cert (kernel-checked:
  `leafSpace4w3_notclean`, `w3_witness_4_2/4_3`, `w3_datum_4`); the n=5
  w=2 side IS the depth receipts (the same leaf space);
- THE PACKAGING: `block5x_packaged`.

**THE HONEST SCOPE (named, never glossed):**

- THE EMITTED-CLASS FORM: every circuit-level theorem quantifies
  circuits whose gates lie in the emitted leaf space (`GatesIn`) — the
  banked class's spec at the leaf level. The closure construction's
  word-set coverage (the class word sets 4058/4154 at n=4 s=4/5,
  103740/181724 at n=5 — all EXACT strata at the depth rungs, per the
  JSON's class_builds) is data-side: regenerated with the instrument's
  own functions, cross-checked against the JSON, and the leaf-level
  datum was re-verified over the FULL word sets data-side (no word in
  the emitted class is silent-at-OFF and fires-at-ON at any of the four
  depth rungs). NOT banked as a Lean lemma: "every ≤s-gate circuit's
  word is in the emitted word set".
- THE SAMPLED/LP-TRUSTED STRATA FLAGGED: the n=5 support-w3 s=3 level
  is SAMPLED in the JSON (rate 0.9991) — it stands under NO theorem
  here; the s=1 rows' WITNESS verdicts (n=4 w=3 s=1: nu* = 2.000 > 1;
  the w=1/w=2 s=1 rows) are SOLVER-TRUSTED PACKING bounds, out of the
  kernel scope, never glossed as uncoverability data. At n=4 w=3 s=1
  clean leaves EXIST against the 3-off cert (16 of them, data-side) —
  the s=1 row's mechanism is the packing bound, not uncoverability; the
  kernel-checked w=3 witness here is the s≥2 rungs' (6-off cert).
- THE NOTREF ABSORPTION's SCOPE: the word-set identity is at the
  EMITTED windows (n=4/5, s≤3 — the notref census is exhaustive there,
  per the JSON); the canonical-form absorption is at the FORM level
  (cost ≤3, ≤2-wire leaves); the lift "every ≤3-gate Ac0DagN circuit
  reduces to a canonical form" (the ref/notref-chain collapse) is
  data-side, named here, NOT claimed as a general lemma. The structural
  reason is named and kernel-checked in its finite form (the atom
  checks), never claimed generally.
- THE EXHIBIT'S SCOPE: THIS window (n=5). The w=3 collapse is a
  window-w datum: at n=4 w=3 the witness holds (kernel-checked at the
  s≥2 rungs); at n=5 w=2 the witness holds (the depth receipts); at n=5
  w=3 the class contains a FULL-CORRECT circuit at ONE gate — the
  negative banked as the negative it is.
- THE CERTS: all cert point lists are verbatim from the JSON's rows
  (the DEPTH certs' six points; the w=3 rungs' own certs — the w=3 loop
  grows A independently per rung). The points' ON/OFF statuses are the
  kernel-checked sat pins.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:**
every definition, theorem and datum above is a FILTER on the receipts
and the rows, never a claim about SAT or circuits. A rung that fails is
a banked negative (the w=3 collapse); a vacuous cell is banked VACUOUS,
never as a datum (the depth certs' empty cert-correct class).
-/

end B5X''')

# ============================================================== the writer
def main():
    upto = int(sys.argv[1]) if len(sys.argv) > 1 else SECTION_COUNT - 1
    text = ''.join(s for s in SECTIONS[:upto + 1])
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote %s (sections 0..%d, %d chars)' % (OUT, upto, len(text)))


if __name__ == '__main__':
    main()
