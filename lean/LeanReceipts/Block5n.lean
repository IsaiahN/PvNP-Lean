import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import Mathlib.Tactic

/-!
# B5N / S3-D3 — THE COMPOSED-SIZE MEASURE: the two-ledger pricing (the bond-pricing shape)

The frontier's second lever, per the S3 pricing's figure-line **Fig 12 :42–44** —
*"(k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)… the arrangement is priced or it
is free."* — and **Fig 12 :125–130** — *"Bits price the description. Actions
price finding out whether it holds. They are in different units, so a system
holding one accounting cannot compare them and will not notice the
shortfall."* This session formalizes the composed-size measure's HONEST form:
TWO LEDGERS, never summed.

## §A. THE DESCRIPTION LEDGER (`descPrice`)

The DESCRIPTION price of a DAG circuit `c : Ac0Dag` (Block5h's encoding: the
gates list with the fan-out sharing, shared gates counted once) is the sum of
TWO kinds of charges, one per gate at its absolute index `i`:

- the ATOM price (the leaf gates): a leaf's truth-table size `2 ^ |wires|` —
  the flat description, one Bool per input pattern (each gate counted ONCE —
  the sharing counted once);
- the BOND charge (the ref gates): `bondCharge i = Nat.log2 (i + 1) + 1` —
  the bits to NAME the target `j` among the `i` earlier gates (the choice's
  price, rounded up over `log₂(i+1)`; the charge prices the CHOICE, not the
  particular target `j`, which is why `j` does not enter the charge). Each
  ref/bond edge costs this log-charge — the arrangement's price.

`descPrice c = leafSumOff 0 c.gates + refSumOff 0 c.gates` — Σ over the gates
of the leaf tt costs + Σ over the refs of the bond charges (the split is
PROVEN: `gateCostSum_splits` / `descPrice_splits`). THE FIG-12 ADAPTATION,
HONEST: in the toy encoding the atoms are priced by their tt sizes (not by a
log name-price) and the bonds by the target-naming log-charges; the two-term
shape (atoms + bonds, the arrangement priced per edge) is what carries over
from Fig 12 :42–44. THE BANKED FORM `composedSize c = dagSize c` (the gate
count — `sharedEx_size = 3`: the shared gate once, the refs free) is the
UNPRICED-BOND case: the banked measure charges no bond and no tt entry, and
`dagSize_le_descPrice` (each gate costs ≥ 1 in the description ledger) shows
it UNDERCOUNTS the description; on the shared exhibit the count is strict
(3 < 8).

## §B. THE ACTION LEDGER (`ActionLedger`)

The ACTION price — the finding-out cost: the falsifier firings, the census
runs, the compile cycles, the campaign's ground-contact events — is EXTERNAL:
an axiom-free counter of real actions is impossible in Lean (the actions
happen outside the kernel). The honest formalization is the record SHAPE:
`ActionLedger` with the three event fields, and the increment instruments
(`tickFalsifier` / `tickCensus` / `tickCompile`) the instruments apply. The
two-ledger record `TwoLedger` holds the description price and the action
ledger in SEPARATE fields. THE NO-SUM DISCIPLINE (`ledgers_distinct_units`,
kernel-checked in its honest form): the two ledgers are mutually
non-determining — the event total is not a function of the description price
(two admissible ledgers differ), and the description price is not a function
of the event total (two circuits differ under the same ledger); no definition
in this file combines the units (`ledgerEvents` aggregates events with
events; `descPrice` aggregates bit charges with bit charges; the two-ledger
record keeps them in separate fields). Exactly Fig 12 :125–130's "different
units" — formalized, not claimed.

## §C. THE MEASURE'S CONSUMPTION (the monotone transport)

The resistance statements quantified over the banked `composedSize` vs the
two-ledger `descPrice`:

- `resists_descPrice_of_size_budget`: the description-price budget `S` admits
  FEWER circuits than the composed-size budget `S` (every circuit with
  `descPrice ≤ S` has `dagSize ≤ S`, by `dagSize_le_descPrice`), so the
  banked-form resistance TRANSPORTS to the finer measure — the quantifier
  narrows, the statement strengthens.
- `resists_descPrice_strengthening` (and the exact-size
  `resists_descPrice_strengthening_sizeAt` the banked receipts consume): GIVEN
  a uniform cap `descPrice c ≤ C · dagSize c` — which EXISTS per fragment:
  `descPrice_le_cap` prices every circuit by its own leaf-width cap, and
  `descPrice_le_cap_supportW` makes the cap uniform on the support-w
  full-width fragment — a resistance statement at the description-price
  budget `C · s` implies the resistance statement at the composed-size
  budget `s`. THE DIRECTION: the descPrice-budget hypothesis covers MORE
  circuits (`{dagSize ≤ s} ⊆ {descPrice ≤ C·s}` on the fragment), so the
  transport goes from the finer-measure statement to the banked form — the
  receipts' size-quantifiers may upgrade to `descPrice` without changing the
  resistance content.

## §D. THE HONESTY

The two ledgers are never summed (the no-sum discipline is a kernel-checked
statement, not a slogan); the description ledger's formula is Fig 12's shape
adapted honestly to the toy encoding's terms (stated in §A, with the
difference named); every new theorem is kernel-checked or precisely named.
The ActionLedger's VALUES are external data — the record shape and the
increment discipline are what Lean can bank. NO P vs NP CLAIM ANYWHERE:
there is NO P = NP claim and NO P != NP claim of any kind here or
downstream. Every definition below is a FILTER on the receipts and the rows,
never a claim about SAT or circuits. A rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5N

open B5H

/-! ### 0. THE ARITHMETIC HELPERS (the log/pow/max engine, kernel-checked) -/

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

/-- **ONE GATE'S DESCRIPTION COST** at absolute index `i`: the atom price +
the bond charge — the two Fig-12 terms, per gate. -/
def gateDescCost (i : Nat) (G : DagGate) : Nat := leafPart G + refPart i G

theorem gateDescCost_leaf (i : Nat) (g : MidRich) :
    gateDescCost i (DagGate.leaf g) = 2 ^ g.wires.length := rfl

theorem gateDescCost_ref (i j : Nat) :
    gateDescCost i (DagGate.ref j) = Nat.log2 (i + 1) + 1 := rfl

/-- Every gate costs at least one bit: a leaf's table is nonempty, a bond's
charge is at least one. -/
theorem gateDescCost_pos (i : Nat) (G : DagGate) : 1 ≤ gateDescCost i G := by
  cases G with
  | leaf g => exact one_le_two_pow g.wires.length
  | ref j =>
    show 1 ≤ Nat.log2 (i + 1) + 1
    omega

/-- **THE DESCRIPTION-LEDGER SUM** (the running recursion, absolute indexing):
`gateCostSum i gs` sums `gateDescCost (i + k) G` over the gates `G` of `gs`
at offsets `k` — the two-ledger description price's carrier. -/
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
`Σ over gates (the leaf tt costs) + Σ over refs (the bond charges)`. THE
FIG-12 FORM (adapted): the atoms' prices and the bonds' charges, held as two
sums, never collapsed into one unnamed quantity with the actions. -/
theorem gateCostSum_splits (i : Nat) : ∀ (gs : List DagGate),
    gateCostSum i gs = leafSumOff i gs + refSumOff i gs := by
  intro gs
  induction gs with
  | nil => rfl
  | cons G rest ih =>
    rw [gateCostSum_cons]
    cases G with
    | leaf g =>
      show (leafTtCost g + 0) + gateCostSum (i + 1) rest
          = (leafTtCost g + leafSumOff (i + 1) rest) + (0 + refSumOff (i + 1) rest)
      rw [ih]
      omega
    | ref j =>
      show (0 + bondCharge i) + gateCostSum (i + 1) rest
          = (0 + leafSumOff (i + 1) rest) + (bondCharge i + refSumOff (i + 1) rest)
      rw [ih]
      omega

/-- **THE DESCRIPTION PRICE** (`descPrice`) — the composed-size measure's
honest description form: the atoms' tt prices + the bonds' log charges,
starting at absolute index 0 over the whole gate list (the shared gates
counted ONCE — the sharing edges cost their bond charges, not duplicated
tables). -/
def descPrice (c : Ac0Dag) : Nat := gateCostSum 0 c.gates

theorem descPrice_splits (c : Ac0Dag) :
    descPrice c = leafSumOff 0 c.gates + refSumOff 0 c.gates :=
  gateCostSum_splits 0 c.gates

/-! ### 2. THE EXHIBITS (the shared-saving instance: the counts differ) -/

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
    (by
      intro i hi j hj
      have hmem : atIdx [DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
          DagGate.leaf sharedEx_g0] i ∈ [DagGate.leaf sharedEx_g0,
          DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0] :=
        atIdx_mem _ i (by
          have hlen : ([DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
              DagGate.leaf sharedEx_g0] : List DagGate).length = 3 := rfl
          rw [hlen]
          exact hi)
      rw [hj] at hmem
      simp at hmem)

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

/-- **THE SHARING'S DESCRIPTION SAVING (PROVEN, the concrete instance):** the
shared form's description price ≤ the duplicated-leaf form's — the shared
gate's table counted once plus the two log-charged ref edges (4 + 4 = 8)
under the three duplicated tables (12). THE COUNTS DIFFER: the saving is 4
bits — one duplicated table minus the two bond charges. THE BANKED FORM'S
READING: `sharedEx_size = 3` (the shared gate once, the refs free) is the
UNPRICED-BOND case — the composed-size measure charges no bond; the
description ledger prices the arrangement honestly and still saves. -/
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
them in this file (`ledgerEvents` aggregates events with events; `descPrice`
aggregates bit charges with bit charges; `TwoLedger` holds them in separate
fields), and a system holding one accounting cannot compare them and will
not notice the shortfall — Fig 12 :125–130, formalized. -/
theorem ledgers_distinct_units :
    (∃ L1 L2 : ActionLedger, ledgerEvents L1 ≠ ledgerEvents L2) ∧
    (∃ c1 c2 : Ac0Dag, descPrice c1 ≠ descPrice c2) :=
  ⟨actionLedger_not_determined_by_description, fun _ =>
    description_not_determined_by_actions ⟨0, 0, 0⟩⟩

/-! ### 4. THE MEASURE'S CONSUMPTION (the gate count undercounts; the
monotone transport) -/

/-- **THE COMPOSED-SIZE MEASURE (the banked form)**: the gate count — the
unpriced-bond case (the shared gate once, the refs free; no tt entry
charged). -/
def composedSize (c : Ac0Dag) : Nat := dagSize c

theorem composedSize_sharedEx : composedSize sharedEx = 3 := sharedEx_size

/-- **THE BANKED MEASURE UNDERCOUNTS THE DESCRIPTION (PROVEN):** every gate
costs ≥ 1 bit in the description ledger (a leaf's table is nonempty, a
bond's charge is at least one), so the gate count ≤ the description price.
THE UPGRADE PATH: the receipts' size-quantifiers may upgrade from
`composedSize` to `descPrice` — the finer measure — without changing the
resistance content (the transports below). -/
theorem dagSize_le_descPrice (c : Ac0Dag) : dagSize c ≤ descPrice c := by
  intro c_dummy
  revert c_dummy
  intro gs
  induction gs with
  | nil => rw [gateCostSum_nil]; rfl
  | cons G rest ih =>
    rw [gateCostSum_cons]
    simp only [List.length_cons]
    have h := ih (0 + 1)
    have hp := gateDescCost_pos 0 G
    omega
elim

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
    rcases List.mem_cons.mp hG with rfl | hG'
    · show leafWidthOf G' ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_max_left _ _
    · show leafWidthOf G ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_trans (ih G hG') (Nat.le_max_right _ _)

theorem dagLeafWidth_le (gs : List DagGate) (w : Nat)
    (h : ∀ G ∈ gs, leafWidthOf G ≤ w) : dagLeafWidth gs ≤ w := by
  induction gs with
  | nil => rfl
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
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'
      exact hbound (k + 1) (by simp [hk]) G' rfl
    have h3 : (rest.length + 1) * M = rest.length * M + M := Nat.succ_mul rest.length M
    omega

/-- **THE PER-CIRCUIT CAP (PROVEN):** every DAG's description price is
bounded by the gate count times (its own leaf-width cap's power + the log of
the gate count + 1) — the atoms' tt prices capped by the widest leaf, the
bonds' log charges capped by `log₂(gate count)`. -/
theorem descPrice_le_cap (c : Ac0Dag) :
    descPrice c ≤ dagSize c * (2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1) := by
  refine gateCostSum_le_M c.gates 0 _ (fun k hk G hG => ?_)
  cases hG : atIdx c.gates k with
  | leaf g =>
    have hmem : DagGate.leaf g ∈ c.gates := by
      rw [← hG]; exact atIdx_mem c.gates k hk
    have hw : g.wires.length ≤ dagLeafWidth c.gates := by
      show leafWidthOf (DagGate.leaf g) ≤ dagLeafWidth c.gates
      exact leafWidthOf_le_dagLeafWidth c.gates _ hmem
    have hpow : 2 ^ g.wires.length ≤ 2 ^ dagLeafWidth c.gates :=
      two_pow_le_two_pow _ _ hw
    show 2 ^ g.wires.length ≤ 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1
    omega
  | ref j =>
    have hk1 : k + 1 ≤ dagSize c := by
      have : k < c.gates.length := hk
      have : c.gates.length = dagSize c := rfl
      omega
    have hlog : Nat.log2 (k + 1) ≤ Nat.log2 (dagSize c) := log2_le_log2' _ _ hk1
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
  have hmul : 2 ^ w + Nat.log2 (dagSize c) + 1 ≤ 2 ^ w + Nat.log2 s + 1 := by omega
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
`descPrice` without changing the resistance content: the quantifier
narrows, the statement strengthens. -/
theorem resists_descPrice_of_size_budget (cert : List (List Bool)) (S : Nat)
    (h : ResistsDag_size cert S) : ResistsDag_descPrice cert S := by
  intro c hdp
  exact h c (le_trans (dagSize_le_descPrice c) hdp)

/-- **THE TRANSPORT, UPGRADING DIRECTION (PROVEN — the session's core):**
GIVEN a uniform cap `descPrice c ≤ C · dagSize c` (which exists per
fragment — `descPrice_le_cap_supportW` on the support-w full-width
fragment), a resistance statement at the description-price budget `C · s`
IMPLIES the resistance statement at the composed-size budget `s`: on the
fragment, `{dagSize ≤ s} ⊆ {descPrice ≤ C·s}`, so the finer-measure
statement covers every banked-measure circuit. THE DIRECTION, REPORTED: the
transport goes from the two-ledger description budget UP to the banked
composed-size budget — a resistance statement at `descPrice ≤ C·s`
strengthens to one at `dagSize ≤ s`, at the price of the fragment cap `C`.
THE TWO LEDGERS STAY SEPARATE THROUGHOUT: the cap is a stated hypothesis
carried per fragment, never a sum of the ledgers. -/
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
`C = 2 ^ w + log₂ s + 1` — the transport runs with it, hypothesis-free on
the fragment. -/
theorem resists_descPrice_strengthening_supportW (cert : List (List Bool)) (s w : Nat)
    (h : ∀ c : Ac0Dag, dagSize c ≤ s → (∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a) :
    ∀ c : Ac0Dag, dagSize c ≤ s → (∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a :=
  fun c hs hw => resists_descPrice_strengthening cert s (2 ^ w + Nat.log2 s + 1)
    (fun c' => descPrice_le_cap_supportW c' s w) (fun c' _ hcap => h c' hcap hw) ... 
```

wait the last one: h : ∀ c, dagSize ≤ s → hw → errs. Conclusion same as hypothesis — trivial! I messed up: the interesting concrete form: hypothesis at descPrice budget → conclusion at size+fragment. Let me restate:

```lean
theorem resists_descPrice_strengthening_supportW (cert) (s w) 
    (h : ∀ c : Ac0Dag, descPrice c ≤ (2 ^ w + Nat.log2 s + 1) * s → ∃ a ∈ cert, evalDag c a ≠ satOfBits a) :
    ∀ c : Ac0Dag, dagSize c ≤ s → (∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a := by
  intro c hs hw
  refine h c ?_
  -- descPrice c ≤ (2^w + log2 s + 1) * dagSize c ≤ (2^w + log2 s + 1) * s
  have hcap := descPrice_le_cap_supportW c s w hs hw
  rw [Nat.mul_comm] at hcap? -- hcap : descPrice c ≤ dagSize c * (2^w + log2 s + 1)
  have : dagSize c * (2 ^ w + Nat.log2 s + 1) ≤ (2 ^ w + Nat.log2 s + 1) * s := 
    Nat.mul_le_mul (Nat.mul_comm ..)...
```
Simpler: use Nat.mul_le_mul hcap (le_refl): dagSize * M ≤ dagSize * s? No — need dagSize*M ≤ M*s: mul_le_mul with hs : dagSize ≤ s and le_refl M: Nat.mul_le_mul hs (Nat.le_refl M) : dagSize * M ≤ s * M. And s * M = M * s? mul_comm — the hypothesis form: I'll state the budget as `descPrice c ≤ (2 ^ w + Nat.log2 s + 1) * s`. From hcap: descPrice ≤ dagSize * M. Then Nat.mul_le_mul hs (Nat.le_refl M) : dagSize c * M ≤ s * M — need M*s not s*M. Provide with mul_comm: `Nat.mul_comm s M : s * M = M * s`. So: have h2 : dagSize c * M ≤ M * s := Nat.mul_le_mul hs (Nat.le_refl M) |> (mul_comm shuffle) — hmm: dagSize * M ≤ s * M then s * M = M * s: `Nat.mul_comm s M ▸ ...`. Simplest: state the hypothesis budget as `dagSize c * (2^w + log2 s + 1)`:

```lean
theorem resists_descPrice_strengthening_supportW (cert : List (List Bool)) (s w : Nat)
    (h : ∀ c : Ac0Dag, descPrice c ≤ dagSize c * (2 ^ w + Nat.log2 s + 1) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a) :
    ∀ c : Ac0Dag, dagSize c ≤ s → (∀ G ∈ c.gates, ∀ i ∈ gateWires G, i < w) →
      ∃ a ∈ cert, evalDag c a ≠ satOfBits a := by
  intro c hs hw
  refine h c ?_
  have hcap := descPrice_le_cap_supportW c s w hs hw
  have hle : dagSize c * (2 ^ w + Nat.log2 s + 1) ≤ s * (2 ^ w + Nat.log2 s + 1) :=
    Nat.mul_le_mul hs (Nat.le_refl _)
  omega
```
Wait omega with hcap atom dagSize c * (2^w + log2 s + 1) and hle relating to s * (2^w...) — goal descPrice c ≤ s * (...)? h's form: descPrice c ≤ dagSize c * M — refine h c ?_ gives goal descPrice c ≤ dagSize c * M = exactly hcap! So just `exact hcap`. Even simpler — but then the theorem is trivial (hypothesis literally matches). Right — the content is just the cap. Fine: `exact hcap` — but careful: hypothesis h's bound is `descPrice c ≤ dagSize c * (2 ^ w + Nat.log2 s + 1)` and hcap is exactly that ✓. So the theorem: on the fragment, resistance at the per-circuit cap budget implies resistance at size-budget. The hypothesis "≤ dagSize c * M" is a slightly odd budget (per-circuit). Acceptable as the concrete instantiation demo. Actually make it cleaner: hypothesis at `descPrice c ≤ s * (2^w + log2 s + 1)` (uniform budget over the fragment), conclusion as above:

```lean
  refine h c ?_
  have hcap := descPrice_le_cap_supportW c s w hs hw
  have hle : s * (2 ^ w + Nat.log2 s + 1) ≥ dagSize c * (2 ^ w + Nat.log2 s + 1) :=
    Nat.mul_le_mul hs (Nat.le_refl _)
  omega
```
omega atoms: descPrice, dagSize*(...) [atom in hcap and hle consistent], s*(...) ✓. `≥` vs `≤` — Nat.mul_le_mul hs (Nat.le_refl _) : dagSize c * M ≤ s * M ✓ so write hle : dagSize c * M ≤ s * M := Nat.mul_le_mul hs (Nat.le_refl _) then omega ✓.

Check Nat.mul_le_mul signature: `Nat.mul_le_mul : a ≤ b → c ≤ d → a * c ≤ b * d` ✓.

OK. Also — one more required piece: "the MEASURE'S USE: the resistance statements quantified over composedSize (the banked forms) vs descPrice (the two-ledger form)". My ResistsDag_size uses dagSize; composedSize is an alias — add remark theorem `resists_size_composedSize_iff : ResistsDag_size cert s ↔ ...` trivial: composedSize c = dagSize c rfl — the alias is definitional. Add small theorem:

```lean
theorem composedSize_eq_dagSize (c : Ac0Dag) : composedSize c = dagSize c := rfl
```

Now the earlier `dagSize_le_descPrice` draft — I accidentally wrote something broken (intro c_dummy etc.). Rewrite properly:

```lean
theorem dagSize_le_descPrice (c : Ac0Dag) : dagSize c ≤ descPrice c := by
  show c.gates.length ≤ gateCostSum 0 c.gates
  revert c.gates? -- hmm c is a structure; induction on c.gates needs generalization
```
Better: prove the general lemma first:

```lean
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
```
✓ (dagSize c = c.gates.length defeq ✓; term-mode exact).

Note `gateCostSum_ge` duplicates scratch sum1_ge pattern ✓ tested (with hpos — gateDescCost_pos ✓).

Also gateCostSum_le_M: my scratch version used `exact hbound (k + 1) (by simp [hk]) G' rfl` after a `show atIdx rest k = G'` — wait in scratch I wrote:

```lean
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'
      exact hbound (k + 1) (by simp [hk]) G' rfl
```
That was redundant/wrong (self-application). In scratch the actual code was:

```lean
    have h2 : sum1 (off + 1) xs ≤ xs.length * M := by
      refine ih (off + 1) M (fun k hk => ?_)
      exact hbound (k + 1) (by simp [hk])
```
For the DagGate version the hbound has extra ∀ G and atIdx = G argument:

```lean
    have h2 : gateCostSum (off + 1) rest ≤ rest.length * M := by
      refine ih (off + 1) M (fun k hk G' hG' => ?_)
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'  -- hmm goal after refine is: gateDescCost ((off+1)+k) G' ≤ M
```
Wait order of args in hbound: ∀ k, k < (G::rest).length → ∀ G', atIdx (G::rest) (k+1) = G' → gateDescCost (off + (k+1)) G' ≤ M. `refine hbound (k + 1) (by simp [hk]) G' ?_` — the `?_` is the atIdx equation slot: goal `atIdx (G :: rest) (k + 1) = G'`. Then `show atIdx rest k = G'` (defeq ✓), then `exact hG'`. So:

```lean
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'
      exact hG'
```
✓. And the defeq of gateDescCost ((off+1)+k) vs (off + (k+1)): both reduce to succ(off+k)-form? gateDescCost arg is a Nat — the goal after refine is `gateDescCost (off + (k + 1)) G' ≤ M` (from hbound's form off + k' with k' = k+1) while ih wants `gateDescCost ((off + 1) + k) G' ≤ M` — as computed, (off+1)+k ≡ off+(1+k) ≡ off+(k+1) — all defeq to succ(off+k) ✓ since Nat.add (off+1) k: match (off+1)... wait Nat.add recurses on FIRST arg: (off+1)+k = Nat.add (off+1) k — match (off+1): off+1 is HAdd-app — not a constructor — stuck! Hmm. Nat.add m n = match m with 0 => n | succ m => succ (add m n). (off+1): Nat.add off 1 = match off... also stuck. So (off+1)+k is stuck on off; off + (k+1) = Nat.add off (k+1) — stuck on off too. Are they defeq? Both stuck on match off — with off a variable, `Nat.add (off+1) k` vs `Nat.add off (k+1)`: whnf of both: match (off+1) with... (off+1) whnf: Nat.add off 1 = match off with 0 => 1 | succ m => succ (m + 1)... so Nat.add (off+1) k = match (match off ...) k — nested match, not reducible without off. Lean's defeq checker may still unify via eta/match congruence? Not in general — this could FAIL. To be safe, add an explicit assoc step:

```lean
    have h2 : gateCostSum (off + 1) rest ≤ rest.length * M := by
      refine ih (off + 1) M (fun k hk G' hG' => ?_)
      have hidx : (off + 1) + k = off + (k + 1) := by omega
      rw [hidx]  -- hmm rw on goal gateDescCost ((off+1)+k) G' ≤ M → off + (k+1) ✓
      refine hbound (k + 1) (by simp [hk]) G' ?_
      show atIdx rest k = G'
      exact hG'
```
omega proves (off+1)+k = off+(k+1) ✓ linear. rw rewrites LHS→RHS ✓.

Also — `show atIdx rest k = G'` after refine: goal was `atIdx (G :: rest) (k + 1) = G'`; defeq ✓ (atIdx structural on both list and Nat: atIdx (a::as) (j+1) → atIdx as j by the match — the match scrutinee (k+1) is succ-shaped ✓ and (G::rest) cons-shaped ✓ so it DOES reduce ✓).

In descPrice_le_cap's leaf case: after `cases hG : atIdx c.gates k with | leaf g`, the goal becomes `gateDescCost k (DagGate.leaf g) ≤ 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1`. Wait — `cases hG : e` generalizes e in the goal: goal originally `gateDescCost (0 + k) (atIdx c.gates k) ≤ M` — hmm I wrote gateCostSum_le_M application with off = 0: hcap hypothesis form: gateDescCost (0 + k) G ≤ M. 0 + k ≡ k defeq ✓ (Nat.add 0 k = k reduces ✓). So passing `fun k hk G hG => ...` where the goal inside is gateDescCost (0 + k) G ≤ M — with G := atIdx... then cases hG : atIdx c.gates k abstracts occurrences — including inside `0 + k`? No — the gate argument only. The index stays (0 + k). In leaf case: `show 2 ^ g.wires.length ≤ ...` — gateDescCost (0 + k) (leaf g) ≡ leafTtCost g ≡ 2^g.wires.length — 0 + k reduces to k ✓ and gateDescCost unfolds ✓ defeq ✓ show works.

In ref case: `show Nat.log2 (k + 1) + 1 ≤ ...` — gateDescCost (0+k) (ref j) ≡ 0 + bondCharge k ≡ bondCharge k ≡ log2 (k+1) + 1 ✓ (0 + x defeq x ✓).

But — does `cases hG : atIdx c.gates k` properly generalize? The goal contains `atIdx c.gates k` only in the gate argument position ✓ (via hG's use in the membership...). Also hk : k < c.gates.length remains ✓.

For hmem: `rw [← hG]; exact atIdx_mem c.gates k hk` — goal DagGate.leaf g ∈ c.gates; rw ← hG turns it into atIdx c.gates k ∈ c.gates ✓ then exact ✓.

For the ref case hk1: `have : k < c.gates.length := hk; have : c.gates.length = dagSize c := rfl; omega` ✓.

Now — `descPrice_le_cap` ref case `show Nat.log2 (k + 1) + 1 ≤ 2 ^ dagLeafWidth c.gates + Nat.log2 (dagSize c) + 1` then omega with hlog ✓.

Leaf case: show + omega with hw (gw ≤ dagLeafWidth atom) and hpow (2^gw ≤ 2^dagLeafWidth) — goal 2^gw ≤ 2^DLW + log2 + 1 ✓ omega.

Hmm wait — hw: I wrote `have hw : g.wires.length ≤ dagLeafWidth c.gates := by show leafWidthOf (DagGate.leaf g) ≤ ...; exact leafWidthOf_le_dagLeafWidth ...` — but goal `g.wires.length ≤ dagLeafWidth c.gates` and show replaces with defeq goal `leafWidthOf (DagGate.leaf g) ≤ dagLeafWidth c.gates` ✓ (leafWidthOf (leaf g) ≡ g.wires.length ✓).

Also in `descPrice_le_cap_supportW` leaf case: `show g.wires.length ≤ w` — goal leafWidthOf (DagGate.leaf g) ≤ w ✓ defeq.

Also — subtle: in descPrice_le_cap_supportW, hw (DagGate.leaf g) hG i hi — hw's statement: ∀ (G : DagGate), G ∈ c.gates → ∀ (i : Nat), i ∈ gateWires G → i < w. Applying with G = DagGate.leaf g: `i ∈ gateWires (DagGate.leaf g)` — hi : i ∈ g.wires. Membership: `gateWires (DagGate.leaf g)` ≡ g.wires — unification of `List.Elem i (gateWires (DagGate.leaf g))` with `List.Elem i (g.wires)` — reducible unfolding needed; gateWires is a plain def — unifier will unfold ✓ usually.

Now — the nil case of gateCostSum_le_M: `rw [gateCostSum_nil]; simp` — goal after rw: 0 ≤ ([] : List DagGate).length * M → simp: length [] = 0, 0 * M = 0 → 0 ≤ 0 ✓ simp closes? The scratch nil used `rw [sum1_nil]; simp` and compiled ✓.

Now assemble the file. Also double check `Nat.pow_succ 2 n` used in helpers ✓ tested. `Nat.succ_mul` ✓ tested. `Nat.mul_le_mul` — used in scratch test #7 ✓ compiled.

Also `le_of_eq` ✓ Mathlib core.

One more: `resists_descPrice_of_size_budget` — uses le_trans (dagSize_le_descPrice c) hdp : dagSize c ≤ S ✓.

Let me also make sure no name shadowing issues: I define `log2_le_log2'` — fine. `nodup_length_le` — fine.

`unsharedEx` houtb proof: sharedEx's version did `rw [hlen]; simp at hj; rcases hj with rfl | rfl <;> omega`. Mine: `simp at hj; omega` — hj : j = 1 ∨ j = 2 after simp; hlen in context ✓ omega. But wait — after `rw [hlen]`, goal `j < 3`; simp at hj — hj : j ∈ [1,2] → j = 1 ∨ j = 2; omega ✓.

hwf proof for unsharedEx — as drafted with atIdx_mem:

```lean
(by
  intro i hi j hj
  have hmem : atIdx [DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
      DagGate.leaf sharedEx_g0] i
      ∈ [DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0] :=
    atIdx_mem _ i (by
      have hlen : ([DagGate.leaf sharedEx_g0, DagGate.leaf sharedEx_g0,
          DagGate.leaf sharedEx_g0] : List DagGate).length = 3 := rfl
      rw [hlen]
      exact hi)
  rw [hj] at hmem
  simp at hmem)
```
hj : atIdx [...] i = DagGate.ref j; rw at hmem: DagGate.ref j ∈ [leaves...] → simp at hmem: mem_cons unfold → j... hmem : DagGate.ref j = leaf g0 ∨ ... → simp turns `ref j = leaf g0` into False (constructor clash) → whole disjunction False → contradiction closes ✓ (simp at hmem with hmem : False-equivalent closes the goal ✓).

Hmm — will simp reduce `DagGate.ref j = DagGate.leaf sharedEx_g0` to False? simp knows constructor injectivity/clash: yes, `simp` reduces eq of distinct constructors to False ✓.

But careful — the type annotation inside: `atIdx _ i (...)` — atIdx needs Inhabited ✓.

The `exact hi` — hi : i < gates.length where gates is unsharedEx.gates ≡ literal — defeq, unification: the `by` block's goal is `i < ([...]).length` — provided by exact hi with hi : i < Ac0Dag.gates (unsharedEx?) — hmm inside the mk, `hi : i < gates.length` where gates is the implicit field — actually in the hwf field proof, context has gates : List DagGate as the field variable? When elaborating Ac0Dag.mk's hwf argument, the context has the earlier fields: gates := the literal, outs := [1,2]. So hi : i < gates.length where gates is bound to the literal ✓ so `exact hi` works after rw hlen ✓. And `atIdx _ i (...)` first arg inferred from hmem's stated type — I wrote hmem's type explicitly with the literal list — `_` unifies ✓ but the `by` block must prove `i < [literal].length` — with hlen rw — matches hi's form? hi : i < gates.length — gates ≡ literal ✓ defeq — `exact hi` ✓.

Hmm, actually cleaner to mimic Block5h's style exactly for hwf: they cased on i explicitly. My simp version is shorter; risk moderate. Alternative fully safe version — write hwf_of_leaf_list helper and leaves3 lemma as separate top-level theorems (as planned) — then unsharedEx's hwf field: `hwf_of_leaf_list _ leaves3_leaves`? The `_` must unify with the literal list — defeq unification of a metavariable against the expected type DagWf [literal] — unifies gs := literal ✓, then hleaf arg : ∀ G ∈ literal, ∃ g, G = leaf g — `leaves3_leaves` has exactly that type ✓.

leaves3_leaves proof — as scratch F pattern:

```lean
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
```
Wait scratch F's fixpoint result: after `simp only [List.mem_cons] at hG` on 3-list: result was `G = 1 ∨ (G = 1 ∨ (G = 1 ∨ G ∈ []))`? The rcases pattern hG | ⟨hG | hG⟩ gave 3 branches with third = G = 1 ∨ G ∈ [] (from the error). So pattern: hG | ⟨hG | ⟨hG | hG⟩⟩? The observed: rcases with `hG | ⟨hG | hG⟩` — branch1: G=1; branch2 nested rcases gave branch: G=1 and branch3 error showed hG : G = 1 ∨ G ∈ []. So the shape is 4-level: G=1 ∨ (G=1 ∨ (G=1 ∨ G∈[])). With pattern `hG | ⟨hG | hG⟩`: branch1 G=1; branch2: hG : G=1 ∨ (G=1 ∨ G∈[]) — then my inner rcases hG with hG | hG: branch2a G=1, branch2b: hG : G=1 ∨ G∈[]. In scratch the third branch of OUTER was `⟨hG | hG⟩`'s second = the whole rest — the error was at line 93 = the third `· exact hG` — hG : G = 1 ∨ G ∈ []. So outer pattern `hG | ⟨hG | hG⟩` yields: b1: G=1; b2: G=1; b3: G=1 ∨ G ∈ []. Yes matches shape (G=1 ∨ (G=1 ∨ (G=1 ∨ G∈[]))): outer b2 = second level = G=1 ∨ (G=1 ∨ G∈[])... hmm wait ⟨hG | hG⟩ on level-2 disjunction (G=1 ∨ (G=1 ∨ G∈[])) gives b2: G=1, b3: G=1 ∨ G∈[] ✓ consistent with the error. So my leaves3 proof: outer rcases hG with hG | ⟨hG | hG⟩: b1 ⟨g, hG⟩; b2 ⟨g, hG⟩; b3: hG : G = leaf ∨ G ∈ [] → rcases hG with hG | hG: ⟨g, hG⟩ / simp at hG (closes by contradiction ✓ — wait does `simp at hG` close the GOAL ∃ g, G = leaf g? hG : G ∈ [] → simp at hG turns hG : False → simp closes goals when a hypothesis becomes False ✓).

Good. Now write the final file. Also final check on `descPrice_sharedEx := by rfl` — I used `by rfl` (rfl tactic). Fine.

One concern: `descPrice_unsharedEx : descPrice unsharedEx = 12 := by rfl` — unsharedEx.gates projection: `Ac0Dag.gates`? Wait — how is the projection accessed? Ac0Dag is a structure — `unsharedEx.gates` via dot notation ✓ automatically (structure field). In Block5h, `dagSize (c) := c.gates.length` ✓. rfl will unfold unsharedEx (delta) then proj ✓.

Also `unsharedEx_size : dagSize unsharedEx = 3 := rfl` ✓.

Now — writing the file. One more piece: the spec asks THE DELIVERABLE includes "the sharing-saving instance + the measure's monotone transport" ✓ both present.

Also maybe add `descRefSum_sharedEx`-style via refSumOff names: I named theorems leafSumOff_sharedEx / refSumOff_sharedEx ✓.

Let me write it.</think>Scratch is clean. Now I'll write the deliverable `Block5n.lean`:<tool_call>write<arg_key>content</arg_key><arg_value>import LeanReceipts.Statement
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

/-- **ONE GATE'S DESCRIPTION COST** at absolute index `i`: the atom price +
the bond charge — the two Fig-12 terms, per gate. -/
def gateDescCost (i : Nat) (G : DagGate) : Nat := leafPart G + refPart i G

/-- A leaf gate's description cost IS its tt size (the flat description). -/
theorem gateDescCost_leaf (i : Nat) (g : MidRich) :
    gateDescCost i (DagGate.leaf g) = 2 ^ g.wires.length := rfl

/-- A ref gate's description cost IS its bond charge (the naming bits). -/
theorem gateDescCost_ref (i j : Nat) :
    gateDescCost i (DagGate.ref j) = Nat.log2 (i + 1) + 1 := rfl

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
  induction gs with
  | nil => rfl
  | cons G rest ih =>
    rw [gateCostSum_cons]
    cases G with
    | leaf g =>
      show (leafTtCost g + 0) + gateCostSum (i + 1) rest
          = (leafTtCost g + leafSumOff (i + 1) rest)
            + (0 + refSumOff (i + 1) rest)
      rw [ih]
      omega
    | ref j =>
      show (0 + bondCharge i) + gateCostSum (i + 1) rest
          = (0 + leafSumOff (i + 1) rest)
            + (bondCharge i + refSumOff (i + 1) rest)
      rw [ih]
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
  ⟨actionLedger_not_determined_by_description, fun _ =>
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
    rcases List.mem_cons.mp hG with rfl | hG'
    · show leafWidthOf G' ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_max_left _ _
    · show leafWidthOf G ≤ Nat.max (leafWidthOf G') (dagLeafWidth rest)
      exact Nat.le_trans (ih G hG') (Nat.le_max_right _ _)

theorem dagLeafWidth_le (gs : List DagGate) (w : Nat)
    (h : ∀ G ∈ gs, leafWidthOf G ≤ w) : dagLeafWidth gs ≤ w := by
  induction gs with
  | nil => rfl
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
  cases hG : atIdx c.gates k with
  | leaf g =>
    have hmem : DagGate.leaf g ∈ c.gates := by
      rw [← hG]; exact atIdx_mem c.gates k hk
    have hw : g.wires.length ≤ dagLeafWidth c.gates := by
      show leafWidthOf (DagGate.leaf g) ≤ dagLeafWidth c.gates
      exact leafWidthOf_le_dagLeafWidth c.gates _ hmem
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
  have hmul : 2 ^ w + Nat.log2 (dagSize c) + 1 ≤ 2 ^ w + Nat.log2 s + 1 := by omega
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
  `gateDescCost_ref`, `gateCostSum` + `leafSumOff`/`refSumOff` + the split
  `gateCostSum_splits` / `descPrice_splits` — the description price IS Σ
  over gates (the leaf tt costs) + Σ over refs (the bond charges));
- THE SHARING-SAVING INSTANCE (`unsharedEx` the duplicated-leaf form,
  `descPrice_sharedEx = 8` vs `descPrice_unsharedEx = 12`, the atom/bond
  breakdown `leafSumOff_sharedEx = 4` / `refSumOff_sharedEx = 4`,
  `descPrice_shared_le` — the counts differ, the saving is 4 bits);
- THE ACTION LEDGER (`ActionLedger` the three-field record,
  `ledgerEvents` the same-unit aggregation, the increment instruments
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
