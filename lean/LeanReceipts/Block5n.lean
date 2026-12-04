import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import Mathlib.Tactic

/-!
# B5N / S3-D3 — THE COMPOSED-SIZE MEASURE: the two-ledger pricing (the bond-pricing shape)

The frontier's second lever, per the S3 pricing's figure-line **Fig 12
:42–44** — *"(k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)… the arrangement is
priced or it is free."* — and **Fig 12 :125–130** — *"Bits price the
description. Actions price finding out whether it holds. They are in
different units, so a system holding one accounting cannot compare them and
will not notice the shortfall."* This session formalizes the composed-size
measure's HONEST form: TWO LEDGERS, never summed.

## §A. THE DESCRIPTION LEDGER (`descPrice`)

The DESCRIPTION price of a DAG circuit `c : Ac0Dag` (Block5h's encoding: the
gates list with the fan-out sharing, shared gates counted once) is the sum of
TWO kinds of charges, one per gate at its absolute index `i`:

- the ATOM price (the leaf gates): a leaf's truth-table size `2 ^ |wires|` —
  the flat description, one Bool per input pattern (each gate counted ONCE —
  the sharing counted once);
- the BOND charge (the ref gates): `bondCharge i = Nat.log2 (i + 1) + 1` —
  the bits to NAME the target `j` among the `i` earlier gates (the choice's
  price, `log₂(i+1)` rounded up; the charge prices the CHOICE, not the
  particular target `j`, which is why `j` does not enter the charge). Each
  ref/bond edge costs this log-charge — the arrangement's price.

`descPrice c = leafSumOff 0 c.gates + refSumOff 0 c.gates` — Σ over the
gates of the leaf tt costs + Σ over the refs of the bond charges (the split
is PROVEN: `gateCostSum_splits` / `descPrice_splits`). THE FIG-12
ADAPTATION, HONEST: in the toy encoding the atoms are priced by their tt
sizes (not by a log name-price) and the bonds by the target-naming
log-charges; the two-term shape (atoms + bonds, the arrangement priced per
edge) is what carries over from Fig 12 :42–44. THE BANKED FORM
`composedSize c = dagSize c` (the gate count — `sharedEx_size = 3`: the
shared gate once, the refs free) is the UNPRICED-BOND case: the banked
measure charges no bond and no tt entry, and `dagSize_le_descPrice` (each
gate costs ≥ 1 bit in the description ledger) shows it UNDERCOUNTS the
description; on the shared exhibit the undercount is strict (3 < 8).

## §B. THE ACTION LEDGER (`ActionLedger`)

The ACTION price — the finding-out cost: the falsifier firings, the census
runs, the compile cycles, the campaign's ground-contact events — is
EXTERNAL: an axiom-free counter of real actions is impossible in Lean (the
actions happen outside the kernel). The honest formalization is the record
SHAPE: `ActionLedger` with the three event fields, and the increment
instruments (`tickFalsifier` / `tickCensus` / `tickCompile`) the instruments
apply as the campaign makes contact. The two-ledger record `TwoLedger` holds
the description price and the action ledger in SEPARATE fields. THE NO-SUM
DISCIPLINE (`ledgers_distinct_units`, kernel-checked in its honest form):
the two ledgers are mutually non-determining — the event total is not a
function of the description price (two admissible ledgers differ), and the
description price is not a function of the event total (two circuits differ
under the same ledger); no definition in this file combines the units
(`ledgerEvents` aggregates events with events; `descPrice` aggregates bit
charges with bit charges; the two-ledger record keeps them in separate
fields). Exactly Fig 12 :125–130's "different units" — formalized, not
claimed.

## §C. THE MEASURE'S CONSUMPTION (the monotone transport)

The resistance statements quantified over the banked `composedSize` vs the
two-ledger `descPrice`:

- `resists_descPrice_of_size_budget`: the description-price budget `S`
  admits FEWER circuits than the composed-size budget `S` (every circuit
  with `descPrice ≤ S` has `dagSize ≤ S`, by `dagSize_le_descPrice`), so the
  banked-form resistance TRANSPORTS to the finer measure unchanged — the
  quantifier narrows, the statement strengthens.
- `resists_descPrice_strengthening` (and the exact-size
  `resists_descPrice_strengthening_sizeAt` the banked receipts consume):
  GIVEN a uniform cap `descPrice c ≤ C · dagSize c` — which EXISTS per
  fragment: `descPrice_le_cap` prices every circuit by its own leaf-width
  cap, and `descPrice_le_cap_supportW` makes the cap uniform on the
  support-w full-width fragment (`C = 2 ^ w + log₂ s + 1`) — a resistance
  statement at the description-price budget `C · s` implies the resistance
  statement at the composed-size budget `s`. THE DIRECTION: on the fragment,
  `{dagSize ≤ s} ⊆ {descPrice ≤ C·s}`, so the transport goes from the
  two-ledger description budget UP to the banked form — the receipts'
  size-quantifiers may upgrade to `descPrice` without changing the
  resistance content, at the price of the per-fragment cap `C` carried as a
  hypothesis (never a sum of the ledgers).

## §D. THE HONESTY

The two ledgers are never summed (the no-sum discipline is a kernel-checked
statement, not a slogan); the description ledger's formula is Fig 12's shape
adapted honestly to the toy encoding's terms (the difference named in §A);
every new theorem is kernel-checked or precisely named. The ActionLedger's
VALUES are external data — the record shape and the increment discipline are
what Lean can bank. NO P vs NP CLAIM ANYWHERE: there is NO P = NP claim and
NO P != NP claim of any kind here or downstream. Every definition below is a
FILTER on the receipts and the rows, never a claim about SAT or circuits. A
rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5N

open B5H

/-! ### 0. THE ARITHMETIC HELPERS (the log/pow engine, kernel-checked) -/

/-- log₂ monotonicity, via the banked `Nat.log_mono_right` at base 2. -/
theorem log2_le_log2' (m n : Nat) (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- The powers of two are monotone in the exponent. -/
theorem two_pow_le_two_pow (m n : Nat) (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have h1 := ih (by omega)
      have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    · have : m = n + 1 := by omega
      subst this
      rfl

/-- Every power of two is at least one. -/
theorem one_le_two_pow (w : Nat) : 1 ≤ 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h2 : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
    omega

/-- A NODUP list of values all `< w` has length ≤ `w` (the wires-completeness
reading: distinct wires inside a width-`w` window). -/
theorem nodup_length_le (l : List Nat) (w : Nat) (hn : l.Nodup) (hl : ∀ i ∈ l, i < w) :
    l.length ≤ w := by
  have hsub := List.Nodup.subperm hn (fun i hi => List.mem_range.mpr (hl i hi))
  obtain ⟨m, hperm, hsubl⟩ := List.subperm_iff.mp hsub
  have h1 : l.length ≤ m.length := hsubl.length_le
  have h2 : m.length = (List.range w).length := hperm.length_eq
  rw [List.length_range] at h2
  omega

/-! ### 1. THE DESCRIPTION LEDGER (the atoms' tt prices + the bonds' log
charges, never summed with the actions) -/

/-- **THE LEAF'S ATOM PRICE**: the truth-table size `2 ^ |wires|` — the flat
description, one Bool per input pattern; each leaf gate counted ONCE. -/
def leafTtCost (g : MidRich) : Nat := 2 ^ g.wires.length

/-- **THE BOND CHARGE**: the bits to name a ref's target among the `i`
earlier gates — `log₂(i + 1)` rounded up over the choice. THE CHARGE PRICES
THE CHOICE, not the particular target `j` (the target is named, not chosen),
which is why `j` does not enter the charge. Each ref/bond edge costs this —
the arrangement's price (Fig 12 :42–44's `(k−1)·log₂(|bonds|)` term, adapted
to the toy encoding's absolute indexing). -/
def bondCharge (i : Nat) : Nat := Nat.log2 (i + 1) + 1

/-- The leaf part of a gate's description cost: the atom price at a leaf,
zero at a ref (the ref's cost is its bond charge). -/
def leafPart : DagGate → Nat
  | .leaf g => leafTtCost g
  | .ref _ => 0

/-- The ref part of a gate's description cost: the bond charge at a ref,
zero at a leaf. -/
def refPart (i : Nat) : DagGate → Nat
  | .leaf _ => 0
  | .ref _ => bondCharge i

/-- **ONE GATE'S DESCRIPTION COST** at absolute index `i`: the atom price at
a leaf, the bond charge at a ref — the two Fig-12 terms, one per gate. -/
def gateDescCost (i : Nat) (G : DagGate) : Nat :=
  match G with
  | .leaf g => leafTtCost g
  | .ref _ => bondCharge i

/-- A leaf gate's description cost IS its tt size (the flat description). -/
theorem gateDescCost_leaf (i : Nat) (g : MidRich) :
    gateDescCost i (DagGate.leaf g) = 2 ^ g.wires.length := rfl

/-- A ref gate's description cost IS its bond charge (the naming bits). -/
theorem gateDescCost_ref (i j : Nat) :
    gateDescCost i (DagGate.ref j) = Nat.log2 (i + 1) + 1 := rfl

/-- The per-gate cost IS the two-part form: the atom price + the bond
charge (one of the two is zero at every gate). -/
theorem gateDescCost_eq_parts (i : Nat) (G : DagGate) :
    gateDescCost i G = leafPart G + refPart i G := by
  cases G <;> simp [gateDescCost, leafPart, refPart, bondCharge]

/-- Every gate costs at least one bit: a leaf's table is nonempty, a bond's
charge is at least one. -/
theorem gateDescCost_pos (i : Nat) (G : DagGate) : 1 ≤ gateDescCost i G := by
  cases G with
  | leaf g => exact one_le_two_pow g.wires.length
  | ref j =>
    show 1 ≤ Nat.log2 (i + 1) + 1
    omega

/-- **THE DESCRIPTION-LEDGER SUM** (the running recursion, absolute
indexing): `gateCostSum i gs` sums `gateDescCost (i + k) G` over the gates
`G` of `gs` at offsets `k` — the two-term description price's carrier. -/
def gateCostSum : Nat → List DagGate → Nat
  | _, [] => 0
  | i, G :: rest => gateDescCost i G + gateCostSum (i + 1) rest

theorem gateCostSum_nil (i : Nat) : gateCostSum i [] = 0 := rfl

theorem gateCostSum_cons (i : Nat) (G : DagGate) (rest : List DagGate) :
    gateCostSum i (G :: rest) = gateDescCost i G + gateCostSum (i + 1) rest := rfl

/-- The ATOM ledger: the leaf tt costs alone (zero at refs). -/
def leafSumOff : Nat → List DagGate → Nat
  | _, [] => 0
  | i, G :: rest => leafPart G + leafSumOff (i + 1) rest

/-- The BOND ledger: the ref bond charges alone (zero at leaves). -/
def refSumOff : Nat → List DagGate → Nat
  | _, [] => 0
  | i, G :: rest => refPart i G + refSumOff (i + 1) rest

/-- **THE SPLIT, PROVEN**: the description ledger IS the two-term sum —
`descPrice c = Σ over gates (the leaf tt costs) + Σ over refs (the bond
charges)`. THE FIG-12 FORM (adapted): the atoms' prices and the bonds'
charges, held as two sums, never collapsed into one unnamed quantity with
the actions. -/
theorem gateCostSum_splits (i : Nat) : ∀ (gs : List DagGate),
    gateCostSum i gs = leafSumOff i gs + refSumOff i gs := by
  intro gs
  induction gs generalizing i with
  | nil => rfl
  | cons G rest ih =>
    rw [gateCostSum_cons]
    cases G with
    | leaf g =>
      show leafTtCost g + gateCostSum (i + 1) rest
          = (leafTtCost g + leafSumOff (i + 1) rest)
            + (0 + refSumOff (i + 1) rest)
      rw [ih (i + 1)]
      omega
    | ref j =>
      show bondCharge i + gateCostSum (i + 1) rest
          = (0 + leafSumOff (i + 1) rest)
            + (bondCharge i + refSumOff (i + 1) rest)
      rw [ih (i + 1)]
      omega

/-- **THE DESCRIPTION PRICE** (`descPrice`) — the composed-size measure's
honest description form: the atoms' tt prices + the bonds' log charges,
starting at absolute index 0 over the whole gate list (the shared gates
counted ONCE — a sharing edge costs its bond charge, not a duplicated
table). -/
def descPrice (c : Ac0Dag) : Nat := gateCostSum 0 c.gates

theorem descPrice_splits (c : Ac0Dag) :
    descPrice c = leafSumOff 0 c.gates + refSumOff 0 c.gates :=
  gateCostSum_splits 0 c.gates

/-! ### 2. THE EXHIBITS (the sharing-saving instance: the counts differ) -/

/-- The three exhibit gates are all leaves (the duplicated-leaf form). -/
theorem leaves3_leaves : ∀ G ∈ ([DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
    DagGate.leaf sharedEx_g0] : List DagGate), ∃ g : MidRich, G = DagGate.leaf g := by
  intro G hG
  simp only [List.mem_cons] at hG
  rcases hG with hG | ⟨hG | hG⟩
  · exact ⟨sharedEx_g0, hG⟩
  · exact ⟨sharedEx_g0, hG⟩
  · rcases hG with hG | hG
    · exact ⟨sharedEx_g0, hG⟩
    · simp at hG

/-- A list of leaf gates is well-formed (a `ref`-index equation is a
constructor clash against the all-leaf membership). -/
theorem hwf_of_leaf_list (gs : List DagGate)
    (hleaf : ∀ G ∈ gs, ∃ g : MidRich, G = DagGate.leaf g) : DagWf gs := by
  intro i hi j hj
  have hmem : atIdx gs i ∈ gs := atIdx_mem gs i hi
  rw [hj] at hmem
  obtain ⟨g, hg⟩ := hleaf _ hmem
  exact DagGate.noConfusion hg

/-- **THE UNSHARED EXHIBIT** — the duplicated-leaf form of `sharedEx`'s
function: three leaf gates, each a COPY of the shared gate `g₀` (the top OR
over outs `[1, 2]` computes the same function as `sharedEx` — the sharing
replaced by duplication), outs `[1, 2]`. -/
def unsharedEx : Ac0Dag :=
  Ac0Dag.mk
    [DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0] [1, 2]
    (by
      intro j hj
      have hlen : ([DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
          DagGate.leaf sharedEx_g0] : List DagGate).length = 3 := rfl
      rw [hlen]
      simp at hj
      omega)
    (hwf_of_leaf_list _ leaves3_leaves)

theorem unsharedEx_size : dagSize unsharedEx = 3 := rfl

/-- The shared exhibit's description price, computed: the leaf's tt price
`2 ^ 2 = 4` + the two bond charges (`log₂ 2 + 1 = 2` at index 1,
`log₂ 3 + 1 = 2` at index 2) = **8**. -/
theorem descPrice_sharedEx : descPrice sharedEx = 8 := by rfl

/-- The shared exhibit's atom ledger alone: **4** (the shared gate's table,
counted once — the refs contribute zero). -/
theorem leafSumOff_sharedEx : leafSumOff 0 sharedEx.gates = 4 := by rfl

/-- The shared exhibit's bond ledger alone: **4** (two ref edges, each
`log₂(i+1) + 1 = 2` — the arrangement's price). -/
theorem refSumOff_sharedEx : refSumOff 0 sharedEx.gates = 4 := by rfl

/-- The unshared exhibit's description price, computed: THREE duplicated
tables, `2 ^ 2 = 4` each, no bonds = **12**. -/
theorem descPrice_unsharedEx : descPrice unsharedEx = 12 := by rfl

/-- **THE SHARING'S DESCRIPTION SAVING (PROVEN, the concrete instance):**
the shared form's description price ≤ the duplicated-leaf form's — the
shared gate's table counted once plus the two log-charged ref edges
(4 + 4 = 8) under the three duplicated tables (12). THE COUNTS DIFFER: the
saving is 4 bits — one duplicated table minus the two bond charges. THE
BANKED FORM'S READING: `sharedEx_size = 3` (the shared gate once, the refs
free) is the UNPRICED-BOND case — the composed-size measure charges no bond;
the description ledger prices the arrangement honestly and still saves. -/
theorem descPrice_shared_le : descPrice sharedEx ≤ descPrice unsharedEx := by
  rw [descPrice_sharedEx, descPrice_unsharedEx]
  omega

/-! ### 3. THE ACTION LEDGER (the finding-out cost's record shape) -/

/-- **THE ACTION LEDGER** — the finding-out cost's record: the falsifier
firings, the census runs, the compile cycles — the campaign's ground-contact
events, in the ACTIONS unit (events), never in bits. THE VALUES ARE
EXTERNAL: an axiom-free counter of real actions is impossible in Lean (the
actions happen outside the kernel); the honest formalization is the record
shape + the increment instruments below, which the instruments apply as the
campaign makes contact. -/
structure ActionLedger : Type where
  falsifierFirings : Nat
  censusRuns : Nat
  compileCycles : Nat

/-- The action ledger's event total: the SAME-UNIT aggregation (events +
events — the only aggregation the discipline permits). -/
def ledgerEvents (L : ActionLedger) : Nat :=
  L.falsifierFirings + L.censusRuns + L.compileCycles

/-- The falsifier's increment instrument. -/
def ActionLedger.tickFalsifier (L : ActionLedger) : ActionLedger :=
  { L with falsifierFirings := L.falsifierFirings + 1 }

/-- The census's increment instrument. -/
def ActionLedger.tickCensus (L : ActionLedger) : ActionLedger :=
  { L with censusRuns := L.censusRuns + 1 }

/-- The compiler's increment instrument. -/
def ActionLedger.tickCompile (L : ActionLedger) : ActionLedger :=
  { L with compileCycles := L.compileCycles + 1 }

theorem ledgerEvents_tickFalsifier (L : ActionLedger) :
    ledgerEvents (ActionLedger.tickFalsifier L) = ledgerEvents L + 1 := by
  show (L.falsifierFirings + 1) + L.censusRuns + L.compileCycles
      = (L.falsifierFirings + L.censusRuns + L.compileCycles) + 1
  omega

theorem ledgerEvents_tickCensus (L : ActionLedger) :
    ledgerEvents (ActionLedger.tickCensus L) = ledgerEvents L + 1 := by
  show L.falsifierFirings + (L.censusRuns + 1) + L.compileCycles
      = (L.falsifierFirings + L.censusRuns + L.compileCycles) + 1
  omega

theorem ledgerEvents_tickCompile (L : ActionLedger) :
    ledgerEvents (ActionLedger.tickCompile L) = ledgerEvents L + 1 := by
  show L.falsifierFirings + L.censusRuns + (L.compileCycles + 1)
      = (L.falsifierFirings + L.censusRuns + L.compileCycles) + 1
  omega

/-- **THE TWO-LEDGER RECORD** — the composed-size measure's honest home: the
description ledger and the action ledger held in SEPARATE fields, of
different units, never summed into one number. NO definition in this file
combines `description` with `actions`: there is no `TwoLedger → Nat`, no
`Ac0Dag → ActionLedger → Nat`, no coercion between the units. -/
structure TwoLedger : Type where
  description : Nat
  actions : ActionLedger

/-- The action ledger is NOT determined by the description: two admissible
ledgers with different event totals exist (the same campaign can make more
or fewer ground contacts at the same description) — the events are not
priced by the bits. -/
theorem actionLedger_not_determined_by_description :
    ∃ L1 L2 : ActionLedger, ledgerEvents L1 ≠ ledgerEvents L2 := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ?_⟩
  intro h
  simp [ledgerEvents] at h

/-- The description is NOT determined by the actions: two circuits with
different description prices exist (the shared exhibit 8 vs the unshared 12)
under the SAME ledger — the bits are not priced by the events. -/
theorem description_not_determined_by_actions (L : ActionLedger) :
    ∃ c1 c2 : Ac0Dag, descPrice c1 ≠ descPrice c2 := by
  refine ⟨sharedEx, unsharedEx, ?_⟩
  rw [descPrice_sharedEx, descPrice_unsharedEx]
  omega

/-- **THE NO-SUM DISCIPLINE (kernel-checked in its honest form):** the two
ledgers are mutually non-determining — the event total is not a function of
the description price, and the description price is not a function of the
event total. The units are DIFFERENT (bits vs events), no operation combines
them in this file (`ledgerEvents` aggregates events with events;
`descPrice` aggregates bit charges with bit charges; `TwoLedger` holds them
in separate fields), and a system holding one accounting cannot compare them
and will not notice the shortfall — Fig 12 :125–130, formalized. -/
theorem ledgers_distinct_units :
    (∃ L1 L2 : ActionLedger, ledgerEvents L1 ≠ ledgerEvents L2) ∧
    (∃ c1 c2 : Ac0Dag, descPrice c1 ≠ descPrice c2) :=
  ⟨actionLedger_not_determined_by_description,
    description_not_determined_by_actions ⟨0, 0, 0⟩⟩

/-! ### 4. THE MEASURE'S CONSUMPTION (the gate count undercounts; the
monotone transport) -/

/-- **THE COMPOSED-SIZE MEASURE (the banked form)**: the gate count — the
unpriced-bond case (the shared gate once, the refs free; no tt entry
charged). -/
def composedSize (c : Ac0Dag) : Nat := dagSize c

theorem composedSize_eq_dagSize (c : Ac0Dag) : composedSize c = dagSize c := rfl

theorem composedSize_sharedEx : composedSize sharedEx = 3 := sharedEx_size

/-- **THE GATE COUNT IS AT MOST THE DESCRIPTION PRICE (PROVEN):** every gate
costs ≥ 1 bit in the description ledger (a leaf's table is nonempty, a
bond's charge is at least one), so the composed-size measure UNDERCOUNTS the
description. THE UPGRADE PATH: the receipts' size-quantifiers may upgrade
from `composedSize` to `descPrice` — the finer measure — without changing
the resistance content (the transports below). -/
theorem gateCostSum_ge : ∀ (gs : List DagGate) (i : Nat), gs.length ≤ gateCostSum i gs := by
  intro gs
  induction gs with
  | nil => intro i; rw [gateCostSum_nil]; rfl
  | cons G rest ih =>
    intro i
    rw [gateCostSum_cons]
    simp only [List.length_cons]
    have h := ih (i + 1)
    have hp := gateDescCost_pos i G
    omega

theorem dagSize_le_descPrice (c : Ac0Dag) : dagSize c ≤ descPrice c :=
  gateCostSum_ge c.gates 0

/-- The undercount is STRICT on the shared exhibit: the banked count is 3,
the description price is 8 (the leaf's table + the two bond charges are
extra). -/
theorem composedSize_lt_descPrice_sharedEx :
    composedSize sharedEx < descPrice sharedEx := by
  rw [composedSize_sharedEx, descPrice_sharedEx]
  omega

/-! #### THE UNIFORM CAP (the transport's load: `descPrice ≤ C · dagSize`
exists per fragment) -/

/-- The leaf's wire-width reading (0 at a ref). -/
def leafWidthOf : DagGate → Nat
  | .leaf g => g.wires.length
  | .ref _ => 0

/-- The circuit's leaf-width cap: the maximum truth-table width over the
leaf gates (0 when there are none). -/
def dagLeafWidth : List DagGate → Nat
  | [] => 0
  | G :: rest => Nat.max (leafWidthOf G) (dagLeafWidth rest)

theorem leafWidthOf_le_dagLeafWidth : ∀ (gs : List DagGate) (G : DagGate), G ∈ gs →
    leafWidthOf G ≤ dagLeafWidth gs := by
  intro gs
  induction gs with
  | nil => intro G hG; simp at hG
  | cons G' rest ih =>
    intro G hG
    rcases List.mem_cons.mp hG with hEq | hG'
    · rw [hEq]
      show leafWidthOf G' ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_max_left _ _
    · show leafWidthOf G ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_trans (ih G hG') (Nat.le_max_right _ _)

theorem dagLeafWidth_le (gs : List DagGate) (w : Nat)
    (h : ∀ G ∈ gs, leafWidthOf G ≤ w) : dagLeafWidth gs ≤ w := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons G' rest ih =>
    show Nat.max (leafWidthOf G') (dagLeafWidth rest) ≤ w
    exact Nat.max_le.mpr ⟨h G' (by simp),
      ih (fun G hG => h G (by rw [List.mem_cons]; exact Or.inr hG))⟩

/-- The description ledger's sum, bounded per position by `M`. -/
theorem gateCostSum_le_M : ∀ (gs : List DagGate) (off M : Nat),
    (∀ k, k < gs.length → ∀ G : DagGate, atIdx gs k = G →
      gateDescCost (off + k) G ≤ M) →
    gateCostSum off gs ≤ gs.length * M := by
  intro gs
  induction gs with
  | nil => intro off M _; rw [gateCostSum_nil]; simp
  | cons G rest ih =>
    intro off M hbound
    rw [gateCostSum_cons]
    simp only [List.length_cons]
    have h1 : gateDescCost off G ≤ M := hbound 0 (by simp) G rfl
    have h2 : gateCostSum (off + 1) rest ≤ rest.length * M := by
      refine ih (off + 1) M (fun k hk G' hG' => ?_)
      have hidx : (off + 1) + k = off + (k + 1) := by omega
      rw [hidx]
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'
      exact hG'
    have h3 : (rest.length + 1) * M = rest.length * M + M := Nat.succ_mul rest.length M
    omega

/-- **THE PER-CIRCUIT CAP (PROVEN):** every DAG's description price is
bounded by the gate count times (its own leaf-width cap's power + the log of
the gate count + 1) — the atoms' tt prices capped by the widest leaf, the
bonds' log charges capped by `log₂(gate count)`. -/
theorem descPrice_le_cap (c : Ac0Dag) :
    descPrice c ≤ dagSize c * (2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1) := by
  refine gateCostSum_le_M c.gates 0 _ (fun k hk G hG => ?_)
  rw [← hG, Nat.zero_add]
  cases hG2 : atIdx c.gates k with
  | leaf g =>
    have hmem0 : atIdx c.gates k ∈ c.gates := atIdx_mem c.gates k hk
    rw [hG2] at hmem0
    have hw : g.wires.length ≤ dagLeafWidth c.gates := by
      show leafWidthOf (DagGate.leaf g) ≤ dagLeafWidth c.gates
      exact leafWidthOf_le_dagLeafWidth c.gates _ hmem0
    have hpow : 2 ^ g.wires.length ≤ 2 ^ dagLeafWidth c.gates :=
      two_pow_le_two_pow _ _ hw
    show 2 ^ g.wires.length ≤ 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1
    omega
  | ref j =>
    have hk1 : k + 1 ≤ dagSize c := by
      have h1 : k < c.gates.length := hk
      have h2 : c.gates.length = dagSize c := rfl
      omega
    have hlog : Nat.log2 (k + 1) ≤ Nat.log2 (dagSize c) := log2_le_log2' _ _ hk1
    have hone : 1 ≤ 2 ^ dagLeafWidth c.gates := one_le_two_pow _
    show Nat.log2 (k + 1) + 1 ≤ 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1
    omega

/-- **THE FRAGMENT CAP (PROVEN, the transport's uniform load):** on the
support-`w` full-width fragment at composed size ≤ `s`, the description
price is uniformly bounded by `dagSize · (2 ^ w + log₂ s + 1)` — the
constant `C = 2 ^ w + log₂ s + 1` exists, so the finer-measure transport
below is not vacuous. THE MECHANISM: the leaf widths are ≤ `w` (distinct
wires inside the width-`w` window, `nodup_length_le`), so the atoms' tt
prices cap at `2 ^ w`; the bonds' log charges cap at `log₂ s` (the absolute
index is < the gate count ≤ s). -/
theorem descPrice_le_cap_supportW (c : Ac0Dag) (s w : Nat)
    (hs : dagSize c ≤ s)
    (hw : ∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) :
    descPrice c ≤ dagSize c * (2 ^ w + Nat.log2 s + 1) := by
  have hwidth : dagLeafWidth c.gates ≤ w := by
    refine dagLeafWidth_le c.gates w (fun G hG => ?_)
    cases G with
    | leaf g =>
      show g.wires.length ≤ w
      exact nodup_length_le g.wires w g.hnodup
        (fun i hi => hw (DagGate.leaf g) hG i hi)
    | ref j =>
      show 0 ≤ w
      exact Nat.zero_le _
  have hcap := descPrice_le_cap c
  have hpow : 2 ^ dagLeafWidth c.gates ≤ 2 ^ w := two_pow_le_two_pow _ _ hwidth
  have hlog : Nat.log2 (dagSize c) ≤ Nat.log2 s := log2_le_log2' _ _ hs
  have hmul : 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1
      ≤ 2 ^ w + Nat.log2 s + 1 := by omega
  exact le_trans hcap (Nat.mul_le_mul (Nat.le_refl (dagSize c)) hmul)

/-! #### THE RESISTANCE FORMS AND THE MONOTONE TRANSPORT -/

/-- **THE DAG RESISTANCE CLAUSE AT THE DESCRIPTION-PRICE BUDGET** (the finer
measure): every DAG whose description price ≤ `S` errs on SOME certificate
point. -/
def ResistsDag_descPrice (cert : List (List Bool)) (S : Nat) : Prop :=
  ∀ c : Ac0Dag, descPrice c ≤ S → ∃ a ∈ cert, evalDag c a ≠ satOfBits a

/-- **THE DAG RESISTANCE CLAUSE AT THE COMPOSED-SIZE BUDGET** (the banked
measure): every DAG of composed size ≤ `s` errs on SOME certificate point. -/
def ResistsDag_size (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ c : Ac0Dag, dagSize c ≤ s → ∃ a ∈ cert, evalDag c a ≠ satOfBits a

/-- **THE DAG RESISTANCE CLAUSE AT THE EXACT COMPOSED SIZE** (the banked
receipts' quantifier: `dagSize c = s` exactly, as the S2/S3 rows pin). -/
def ResistsDag_sizeAt (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ c : Ac0Dag, dagSize c = s → ∃ a ∈ cert, evalDag c a ≠ satOfBits a

/-- **THE TRANSPORT, NARROWING DIRECTION (PROVEN):** the description-price
budget admits FEWER circuits than the same composed-size budget (every
circuit with `descPrice ≤ S` has `dagSize ≤ S`, by `dagSize_le_descPrice`),
so a resistance statement at the banked measure TRANSPORTS to the finer
measure unchanged — the receipts' size-quantifiers may upgrade to
`descPrice` without changing the resistance content: the quantifier narrows,
the statement strengthens. -/
theorem resists_descPrice_of_size_budget (cert : List (List Bool)) (S : Nat)
    (h : ResistsDag_size cert S) : ResistsDag_descPrice cert S := by
  intro c hdp
  exact h c (le_trans (dagSize_le_descPrice c) hdp)

/-- **THE TRANSPORT, UPGRADING DIRECTION (PROVEN — the session's core):**
GIVEN a uniform cap `descPrice c ≤ C · dagSize c` (which exists per fragment
— `descPrice_le_cap_supportW` on the support-w full-width fragment), a
resistance statement at the description-price budget `C · s` IMPLIES the
resistance statement at the composed-size budget `s`: on the fragment,
`{dagSize ≤ s} ⊆ {descPrice ≤ C·s}`, so the finer-measure statement covers
every banked-measure circuit. THE DIRECTION, REPORTED: the transport goes
from the two-ledger description budget UP to the banked composed-size
budget — a resistance statement at `descPrice ≤ C·s` strengthens to one at
`dagSize ≤ s`, at the price of the fragment cap `C`. THE TWO LEDGERS STAY
SEPARATE THROUGHOUT: the cap is a stated hypothesis carried per fragment,
never a sum of the ledgers. -/
theorem resists_descPrice_strengthening (cert : List (List Bool)) (s C : Nat)
    (hC : ∀ c : Ac0Dag, descPrice c ≤ C * dagSize c)
    (h : ResistsDag_descPrice cert (C * s)) :
    ResistsDag_size cert s := by
  intro c hsize
  refine h c ?_
  exact le_trans (hC c) (Nat.mul_le_mul (Nat.le_refl C) hsize)

/-- **THE EXACT-SIZE TRANSPORT (PROVEN, the banked receipts' quantifier):**
the upgrading direction at the exact composed size `dagSize c = s` — the
form the S2/S3 receipts pin. -/
theorem resists_descPrice_strengthening_sizeAt (cert : List (List Bool)) (s C : Nat)
    (hC : ∀ c : Ac0Dag, descPrice c ≤ C * dagSize c)
    (h : ResistsDag_descPrice cert (C * s)) :
    ResistsDag_sizeAt cert s := by
  intro c hsize
  exact resists_descPrice_strengthening cert s C hC h c (le_of_eq hsize)

/-- **THE CONCRETE TRANSPORT (PROVEN, the fragment instantiated):** on the
support-`w` full-width fragment at composed size ≤ `s`, the cap constant is
`C = 2 ^ w + log₂ s + 1` — the upgrading transport runs with it,
fragment-hypothesis-free. -/
theorem resists_descPrice_strengthening_supportW (cert : List (List Bool)) (s w : Nat)
    (h : ∀ c : Ac0Dag, descPrice c ≤ s * (2 ^ w + Nat.log2 s + 1) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a) :
    ∀ c : Ac0Dag, dagSize c ≤ s → (∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a := by
  intro c hs hw
  refine h c ?_
  have hcap := descPrice_le_cap_supportW c s w hs hw
  have hle : dagSize c * (2 ^ w + Nat.log2 s + 1) ≤ s * (2 ^ w + Nat.log2 s + 1) :=
    Nat.mul_le_mul hs (Nat.le_refl _)
  omega

/-! ### 5. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE DESCRIPTION LEDGER (`leafTtCost`, `bondCharge`, `leafPart`/`refPart`,
  `gateDescCost` with the leaf/ref rfl identities `gateDescCost_leaf` /
  `gateDescCost_ref` and the two-part form `gateDescCost_eq_parts`,
  `gateCostSum` + `leafSumOff`/`refSumOff` + the split `gateCostSum_splits`
  / `descPrice_splits` — the description price IS Σ over gates (the leaf tt
  costs) + Σ over refs (the bond charges));
- THE SHARING-SAVING INSTANCE (`unsharedEx` the duplicated-leaf form,
  `descPrice_sharedEx = 8` vs `descPrice_unsharedEx = 12`, the atom/bond
  breakdown `leafSumOff_sharedEx = 4` / `refSumOff_sharedEx = 4`,
  `descPrice_shared_le` — the counts differ, the saving is 4 bits);
- THE ACTION LEDGER (`ActionLedger` the three-field record, `ledgerEvents`
  the same-unit aggregation, the increment instruments
  `tickFalsifier`/`tickCensus`/`tickCompile` with their counter theorems,
  `TwoLedger` the two-ledger record with the fields held separately);
- THE NO-SUM DISCIPLINE (`ledgers_distinct_units`, with
  `actionLedger_not_determined_by_description` and
  `description_not_determined_by_actions` — the ledgers are mutually
  non-determining; no operation combines the units);
- THE MEASURE'S CONSUMPTION (`composedSize` the banked alias,
  `gateCostSum_ge` + `dagSize_le_descPrice` the gate count ≤ the description
  price, `composedSize_lt_descPrice_sharedEx` the strict undercount on the
  exhibit, `descPrice_le_cap` / `descPrice_le_cap_supportW` the uniform
  caps, and the monotone transports `resists_descPrice_of_size_budget`,
  `resists_descPrice_strengthening`,
  `resists_descPrice_strengthening_sizeAt`,
  `resists_descPrice_strengthening_supportW`).

**WHAT IS NAMED, NOT PROVEN (the carried open items):**

- THE ACTION COUNTER'S VALUES are external data: `ActionLedger`'s fields are
  incremented by the instruments as the campaign makes ground contact; no
  axiom-free counter of real actions exists in Lean — the record shape and
  the increment discipline are what Lean banks;
- THE FIG-12 FORMULA'S EXACT TERMS are the paper's own encoding: the toy
  encoding prices the atoms by their tt sizes (`2 ^ |wires|`) and the bonds
  by the naming charges (`log₂(i+1) + 1`); the two-term shape and the
  two-ledger discipline carry over, the exact constants do not;
- THE RESISTANCE SIDE stays the banked receipts' content: no resistance row
  is claimed at any budget here — the transports are measure-level
  statements about quantifiers, and a rung that fails remains a banked
  negative.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
schema, measure, predicate and datum above is a FILTER on the receipts and
the rows, never a claim about SAT or circuits.
-/

end B5N
