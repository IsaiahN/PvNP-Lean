import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5f
import LeanReceipts.Block5g
import LeanReceipts.Block5h
import LeanReceipts.Block5m
import LeanReceipts.Block5n
import LeanReceipts.Block5o
import Mathlib.Tactic

/-!
# B5R / S3-INTEGRATION — THE COMPOSED CLASSES' UNIFIED MACHINERY: the three
banked levers' forms consumed

The frontier's integration session: Block5m (the budgeted composition's bite),
Block5n (the composed measure's two ledgers) and Block5o (the internal-NOT
polarity) are CONSUMED — their banked forms composed into the composed
classes' unified certificate-side machinery. This is a NEW file: nothing
existing is touched. THE HONESTY: the assembly consumes the banked levers'
forms VERBATIM (no new mathematics — the integration's content is the
composition of the banked pieces); every new theorem is kernel-checked or
precisely named; the two-ledger discipline is carried (never summed); there
is NO P vs NP claim anywhere.

## §A. WHAT ASSEMBLES (the four deliverables)

1. **THE BUDGETED-D4 CLASS'S INVARIANT-SIDE** (`CertInvD4B`): Block5g's
   `CertInvD4` mirrored with Block5m's budgeted resistance clause
   `ResistsD4B` consumed — the uniformity + the separation + the resistance
   over the BUDGETED class. The transport at the certificate level
   (`certInvD4B_of_resistsRich`, `certInvD4B_of_certInvAC0`, the banked
   instantiation `certInvD4B_A5`): the S2 resistance implies the budgeted
   resistance — Block5m's direction (`resistsD4B_of_resistsRich`) carried one
   clause up. The budget's bite at the certificate level: the budgeted
   class's receipts are the COMPACT receipts — the mirror-compactness
   (`ReceiptCompact1`: every circuit's function is describable at inner
   budget 1, through Block5m's `bud1Gate`) and the description-saving
   instance (`CompactReceiptPair`, pinned 2 < 4 through Block5m's
   `xorD4`/`xorFlat`) — the budgeted class's certificates describe smaller,
   never a stronger claim. The exact-strength datums carry too: at b ≥ 1 the
   budgeted certificate IS the unbudgeted one
   (`certInvD4B_b1_iff`, through Block5m's `resistsD4B_iff_resistsD4`); at
   b = 0 it collapses to the ON-point existence
   (`certInvD4B_zero_on_iff`, through Block5m's `resistsD4B_zero_iff`).
2. **THE MEASURE'S CONSUMPTION**: the composed classes' size quantifiers
   UPGRADED to the two-ledger form. The D4 class gets its own description
   price `d4DescPrice` (each D4 gate priced by its mirror leaf's tt cost —
   the atom ledger; the bond term is the DAG class's, since the D4 image
   list is all-leaves), with the gate count ≤ the description price
   (`d4Size_le_d4DescPrice`, the `dagSize_le_descPrice` analogue) and the
   per-fragment cap `d4DescPrice_le_two_pow_supportW` (the
   `descPrice_le_cap_supportW` analogue at C = 2^w). The resistance clauses
   restated at the descPrice measure (`ResistsD4B_descPrice`,
   `CertInvD4B_descPrice`) with both transports: the NARROWING
   (`resistsD4B_descPrice_of_size` — the finer quantifier, the
   `resists_descPrice_of_size_budget` analogue) and the CAP-CARRIED upgrade
   (`resistsD4B_upgraded_supportW` — the
   `resists_descPrice_strengthening` analogue with the banked cap consumed).
   The DAG class's transports are Block5n's own, APPLIED at the certificate
   level (`certInvDag_descPrice_of` — the narrowing;
   `certInvDag_of_descPrice_cap` — the cap-carried upgrade, the exact form
   `resists_descPrice_strengthening` consumes). The no-sum discipline is
   consumed verbatim (`composed_measure_no_sum`: the two ledgers stay
   mutually non-determining, extended with the D4 price's own exhibit).
3. **THE POLARITY'S CONSUMPTION**: the notref class's errs-directions
   discipline at the certificate level. The NOT-extended DAG class gets its
   certificate-side (`CertInvDagN` with `ResistsDagN`); the locality
   theorem's consequences are carried (`cert_notref_locality` — the errs
   flip EXACTLY on the decisive points; `cert_notref_unchanged_off` — the
   eval preserved OFF them); the falsifier's shape is carried
   (`cert_polarity_discipline` — the errs membership inverts on the whole
   certificate under a collapse; `cert_polarity_errsSet` — the variant's
   errs-set IS the pre-insertion circuit's clean-set;
   `cert_polarity_onoff` — the ON/OFF composition inverts per sign); and
   the polarity-aware resistance forms are stated (`PolarityAware`,
   `polarity_clean_inverts` — a CLEAN certificate becomes FULLY-ERRS after
   a collapse; `polarity_on_err_inverts` — the ON-point false-negatives
   invert; `ResistsDagN_polarity` — the resistance + the polarity
   discipline packaged). Block5o's honesty is carried: the falsifier's
   shape is banked AS A SHAPE — whether a collapse fires on any data is a
   data question, never claimed.
4. **THE UNIFIED STATEMENT** (`CertInvComposed`): the budgeted D4
   invariant-side + the DAG invariant-side + the NOT-extended DAG
   invariant-side, ASSEMBLED as the conjunction of the three per-class
   certificate-sides. THE HONEST SCOPE: the unified form is the machinery's
   ASSEMBLY (the levers' forms composed — `certInvComposed_eq_conj` is
   `Iff.rfl`), NOT a new claim; the resistance statements are carried PER
   CLASS (the classes differ — `certInvComposed_d4B_leg` /
   `certInvComposed_dag_leg` / `certInvComposed_dagN_leg` extract them
   separately); no resistance row over any class is claimed here, and no
   resistance over the UNION of the classes is claimed at all. The
   two-ledger-measure unified variant `CertInvComposedM` is stated with the
   transports into it (`certInvComposedM_of_size`).

## §B. THE HONESTY

NO P vs NP claim and NO P != NP claim anywhere. Every definition is a FILTER
on the receipts, never a claim about SAT or circuits. The assembly adds no
new resistance content: the D4B leg is banked from A5 through Block5m's
transport (`certInvD4B_A5`); the DAG and NOT-extended-DAG legs have NO
banked receipt (their certificate-sides are machinery, not data — the
resistance stays the carried open question Block5n named). A rung that
fails is a banked negative.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5R

open B5G B5H B5M B5N B5O

/-- A local `Inhabited` instance for the D4 gate (the junk term for the
total `atIdx` reader over `List D4Gate`): the empty-support constant-false
gate — the same junk pattern the banked `falseGate` uses. -/
instance : Inhabited D4Gate :=
  ⟨D4Gate.mk [] (Ac0Rich.mk [])
    (by intro g hg i hi
        have hg' : g ∈ ([] : List MidRich) := hg
        simp at hg')
    (by exact List.Pairwise.nil)⟩

/-! ### 0. THE HELPERS (the all-leaf ledger's base) -/

/-- The BOND ledger of an all-leaf gate list is ZERO: no `ref` occurs, so no
bond charge enters — the D4 mirror image's ledger shape. -/
theorem refSumOff_zero_of_leaves : ∀ (gs : List DagGate) (i : Nat),
    (∀ G ∈ gs, ∃ g : MidRich, G = DagGate.leaf g) → refSumOff i gs = 0 := by
  intro gs
  induction gs with
  | nil => intro _ _; rfl
  | cons G rest ih =>
    intro i hleaf
    obtain ⟨g, hg⟩ := hleaf G (by simp)
    subst hg
    have h0 : refPart i (DagGate.leaf g) = 0 := rfl
    have h1 := ih (i + 1)
      (fun G' hG' => hleaf G' (by rw [List.mem_cons]; exact Or.inr hG'))
    show refPart i (DagGate.leaf g) + refSumOff (i + 1) rest = 0
    rw [h0, h1]

/-! ### 1. THE BUDGETED-D4 CLASS'S INVARIANT-SIDE (the mirror of
Block5g's `CertInvD4`, with Block5m's budgeted resistance clause consumed) -/

/-- **THE BUDGETED D4 CORRECTED INVARIANT** (`CertInvD4`'s mirror with the
BUDGETED resistance clause consumed — Block5m's `ResistsD4B` verbatim): the
uniformity + the separation + the resistance over the BUDGETED class. -/
def CertInvD4B (b s w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsD4B cert s b w n

/-- **THE TRANSPORT AT THE CERTIFICATE LEVEL (PROVEN — Block5m's direction
carried one clause up):** the S2 resistance implies the budgeted resistance,
for EVERY budget `b` — the banked `resistsD4B_of_resistsRich` (through the
budget-free containment) consumes; the uniformity and separation clauses
carry verbatim. THE HONEST READING: the budgeted certificate-side is the S2
certificate-side's RESTRICTION — trivially implied, never stronger. -/
theorem certInvD4B_of_resistsRich (cert : List (List Bool)) (s b w n : Nat)
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (h : ResistsRich cert s w n) : CertInvD4B b s w n cert :=
  ⟨hu, hsep, resistsD4B_of_resistsRich cert s b w n h⟩

/-- The S2 certificate transports to the budgeted D4 certificate (for every
budget `b`) — the certificate-level form of Block5m's transport. -/
theorem certInvD4B_of_certInvAC0 (cert : List (List Bool)) (s b w n : Nat)
    (h : B5F.CertInvAC0 s w n cert) : CertInvD4B b s w n cert :=
  certInvD4B_of_resistsRich cert s b w n h.1 h.2.1 h.2.2

/-- **THE BANKED INSTANTIATION (PROVEN):** A5's S2 receipt carries the
BUDGETED D4 invariant at rung 1, at EVERY budget `b` — the compact receipts
are available from the same S2 receipt, no new census needed. -/
theorem certInvD4B_A5 (b : Nat) : CertInvD4B b 1 1 8 A5 :=
  certInvD4B_of_resistsRich A5 1 b 1 8 a5_uniform B5F.mutuallySep_A5
    a5_rich_resists

/-! #### The exact-strength datums at the certificate level -/

/-- **THE B ≥ 1 CERTIFICATE EQUIVALENCE (PROVEN — the honest datum):** at
any budget ≥ 1 the budgeted certificate-side is EXACTLY the unbudgeted one —
Block5m's `resistsD4B_iff_resistsD4` consumed on the resistance leg (the
budget ≥ 1 restricts nothing functionally; the bite is in the DESCRIPTION
accounting below). -/
theorem certInvD4B_b1_iff (cert : List (List Bool)) (s b w n : Nat)
    (hb1 : 1 ≤ b) : CertInvD4B b s w n cert ↔ CertInvD4 s b w n cert := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (resistsD4B_iff_resistsD4 cert s b w n hb1).mp h.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, (resistsD4B_iff_resistsD4 cert s b w n hb1).mpr h.2.2⟩

/-- **THE B = 0 CERTIFICATE COLLAPSE (PROVEN):** at budget 0 (with the
support-0 corner the collapse rides) the budgeted certificate-side at
s ≥ 1 says EXACTLY: uniform, separated, and the certificate carries a TRUE
point — Block5m's `resistsD4B_zero_iff` consumed on the resistance leg. -/
theorem certInvD4B_zero_on_iff (cert : List (List Bool)) (s n : Nat) (hs : 1 ≤ s) :
    CertInvD4B 0 s 0 n cert ↔
      ((∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ∃ a ∈ cert, satOfBits a = true) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (resistsD4B_zero_iff cert s n hs).mp h.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, (resistsD4B_zero_iff cert s n hs).mpr h.2.2⟩

/-! #### The budget's bite at the certificate level: the COMPACT receipts -/

/-- **THE COMPACT RECEIPT (the description-saving instance's predicate
form):** a D4 gate `G` and a flat gate `f` computing THE SAME function on
ALL inputs, with the budgeted (composed) description STRICTLY SMALLER than
the flat table — the counts differ. -/
def CompactReceiptPair (G : D4Gate) (f : MidRich) : Prop :=
  (∀ a : List Bool, d4GateEval G a = midEvalR f a) ∧ richSize G.inner < f.tt.length

/-- **THE SAVING INSTANCE, PINNED (PROVEN):** the compact receipts exist —
Block5m's XOR exhibit: the composed form at richSize 2 vs the flat 4-row
table, `2 < 4`, same function on ALL inputs. -/
theorem compactReceiptPair_exists :
    ∃ G f, CompactReceiptPair G f :=
  B5M.description_saving_exists

/-- **THE SAVING INSTANCE'S NUMBERS, PINNED (PROVEN):** the exhibit's exact
counts — the composed inner at richSize **2**, the flat table at **4**
rows. -/
theorem compactReceiptPair_pin :
    ∃ G f, CompactReceiptPair G f ∧ richSize G.inner = 2 ∧ f.tt.length = 4 :=
  ⟨B5M.xorD4, B5M.xorFlat,
    ⟨fun a => B5M.xorD4_eval a, by
      rw [B5M.xorD4_inner_size, B5M.xorFlat_tt_size]
      decide⟩,
    rfl, rfl⟩

/-- **THE MIRROR-COMPACTNESS (the receipts' per-circuit form):** every D4
circuit's function is describable by a BUDGET-1 circuit — Block5m's
`bud1Gate` mirror consumed (the eval identity `evalD4_bud1_eq`, the budget
`bud1Gate_budget`). THE HONEST NOTE: this is the honest counterweight's
certificate-level shadow — the budget ≥ 1 restricts NOTHING at the function
level (the tables are data), so the receipts' compactness is a DESCRIPTION
datum, never a function-set restriction. -/
def ReceiptCompact1 (c : Ac0D4) : Prop :=
  ∃ c' : Ac0D4, (∀ a : List Bool, evalD4 c' a = evalD4 c a) ∧ BudgetedD4 1 c'

/-- **THE MIRROR-COMPACTNESS, PROVEN (for EVERY circuit):** the budget-1
mirror witnesses `ReceiptCompact1` — same eval on all inputs, every gate's
inner at richSize 1. -/
theorem receiptCompact1 (c : Ac0D4) : ReceiptCompact1 c :=
  ⟨Ac0D4.mk (c.gates.map B5M.bud1Gate), B5M.evalD4_bud1_eq c, by
    intro G' hG'
    obtain ⟨G, hG, hge⟩ := List.mem_map.mp hG'
    rw [← hge, B5M.bud1Gate_budget]⟩

/-- **THE BITE AT THE CERTIFICATE LEVEL (PROVEN — the assembly of the two
banked compactness forms):** a certificate carrying the budgeted invariant
coexists with (i) the description-SAVING instance (the composed description
strictly smaller than the flat table, 2 < 4) and (ii) the mirror-compactness
of EVERY budgeted circuit (the function describable at inner budget 1).
THE HONEST READING: the budget's bite at the certificate level is the
RECEIPT COMPACTNESS — the budgeted class's certificates describe smaller —
never a stronger resistance claim. -/
theorem certInvD4B_bite (b s w n : Nat) (cert : List (List Bool))
    (h : CertInvD4B b s w n cert) :
    (∃ G f, CompactReceiptPair G f) ∧ (∀ c : Ac0D4, BudgetedD4 b c → ReceiptCompact1 c) :=
  ⟨compactReceiptPair_exists, fun c _ => receiptCompact1 c⟩

/-! ### 2. THE MEASURE'S CONSUMPTION: the two-ledger form, applied -/

/-! #### The D4 class's description price (the atom ledger; the bond term is
the DAG class's — the D4 mirror image is all-leaves) -/

/-- **THE D4 DESCRIPTION PRICE** (the two-ledger form at the D4 class): each
D4 gate priced by its MIRROR leaf's truth-table cost — the flat description
of the gate's function (`2 ^ |wires|`), one charge per gate, counted once.
THE HONEST SHAPE NOTE: the D4 image list is all-leaves, so the BOND term is
zero here (`d4DescPrice_eq_leafSum`); the bond term's appearance is the DAG
class's (Block5n's `descPrice`, consumed below). -/
def d4DescPrice (c : Ac0D4) : Nat :=
  gateCostSum 0 (c.gates.map (fun G => DagGate.leaf (mirrorGate G)))

/-- **THE TWO-TERM SPLIT AT D4 (PROVEN):** the D4 description price IS its
atom ledger — the leaf tt costs' sum, the bond ledger empty (the all-leaf
image list). -/
theorem d4DescPrice_eq_leafSum (c : Ac0D4) :
    d4DescPrice c = leafSumOff 0 (c.gates.map (fun G => DagGate.leaf (mirrorGate G))) := by
  unfold d4DescPrice
  rw [gateCostSum_splits 0]
  have hleaf : ∀ G ∈ c.gates.map (fun G => DagGate.leaf (mirrorGate G)),
      ∃ g : MidRich, G = DagGate.leaf g := by
    intro G hG
    obtain ⟨G', _, hge⟩ := List.mem_map.mp hG
    exact ⟨mirrorGate G', hge.symm⟩
  rw [refSumOff_zero_of_leaves _ 0 hleaf]
  rfl

/-- **THE GATE COUNT ≤ THE DESCRIPTION PRICE (PROVEN — the
`dagSize_le_descPrice` analogue at D4):** every D4 gate costs ≥ 1 bit in the
description ledger (the mirror leaf's table is nonempty), so the gate-count
measure UNDERCOUNTS the description. -/
theorem d4Size_le_d4DescPrice (c : Ac0D4) : d4Size c ≤ d4DescPrice c := by
  have h := gateCostSum_ge (c.gates.map (fun G => DagGate.leaf (mirrorGate G))) 0
  rw [List.length_map] at h
  show c.gates.length ≤ gateCostSum 0 (c.gates.map (fun G => DagGate.leaf (mirrorGate G)))
  exact h

/-- **THE PER-FRAGMENT CAP AT D4 (PROVEN — the `descPrice_le_cap_supportW`
analogue at the concrete constant C = 2^w):** on the support-w fragment the
D4 description price is bounded by the gate count times `2 ^ w` (the mirror
leaf's wires are the gate's own support, each of length ≤ w). -/
theorem d4DescPrice_le_two_pow_supportW (c : Ac0D4) (w : Nat) (h : d4SupportW c w) :
    d4DescPrice c ≤ d4Size c * 2 ^ w := by
  have h0 : d4Size c = (c.gates.map (fun G => DagGate.leaf (mirrorGate G))).length := by
    rw [List.length_map]
    rfl
  unfold d4DescPrice
  rw [h0]
  refine gateCostSum_le_M (c.gates.map (fun G => DagGate.leaf (mirrorGate G))) 0 (2 ^ w) ?_
  intro k hk G hG
  have hk' : k < c.gates.length := by rw [List.length_map] at hk; exact hk
  have hmap : atIdx (c.gates.map (fun G => DagGate.leaf (mirrorGate G))) k
      = DagGate.leaf (mirrorGate (atIdx c.gates k)) :=
    atIdx_map (fun G => DagGate.leaf (mirrorGate G)) c.gates k hk'
  rw [← hG, hmap, Nat.zero_add, gateDescCost_leaf]
  show 2 ^ (atIdx c.gates k).wires.length ≤ 2 ^ w
  exact two_pow_le_two_pow _ _ (h (atIdx c.gates k) (atIdx_mem c.gates k hk'))

/-- The exhibit: the XOR gate's D4 description price is **4** (the flat
2-wire table's cost — the mirror leaf prices the function's table). -/
theorem d4DescPrice_xorD4 : d4DescPrice (Ac0D4.mk [B5M.xorD4]) = 4 := by rfl

/-- The exhibit: the constant-false gate's D4 description price is **1**
(the empty-support table). -/
theorem d4DescPrice_falseGate : d4DescPrice (Ac0D4.mk [B5M.falseGate]) = 1 := by rfl

/-- **THE D4 LEDGER'S OWN EXHIBIT (PROVEN):** two D4 circuits with different
description prices — the counts differ at the finer measure. -/
theorem d4DescPrices_differ :
    ∃ c1 c2 : Ac0D4, d4DescPrice c1 ≠ d4DescPrice c2 :=
  ⟨Ac0D4.mk [B5M.xorD4], Ac0D4.mk [B5M.falseGate], by
    rw [d4DescPrice_xorD4, d4DescPrice_falseGate]
    omega⟩

/-! #### The resistance clauses at the descPrice measure, and the transports -/

/-- **THE BUDGETED D4 RESISTANCE CLAUSE AT THE DESCRIPTION-PRICE BUDGET**
(the finer quantifier): every BUDGETED D4 circuit whose description price ≤
`S` errs on SOME certificate point. -/
def ResistsD4B_descPrice (cert : List (List Bool)) (S b w n : Nat) : Prop :=
  ∀ c : Ac0D4, BudgetedD4 b c → d4DescPrice c ≤ S → d4SupportW c w → d4Width n c →
    ∃ a ∈ cert, evalD4 c a ≠ satOfBits a

/-- **THE BUDGETED D4 RESISTANCE CLAUSE AT THE SIZE BUDGET** (the ≤ form;
the banked receipts' exact-size quantifier is the special case at the
pinned size — the ≤ form is what the transports compose with). -/
def ResistsD4B_size (cert : List (List Bool)) (s b w n : Nat) : Prop :=
  ∀ c : Ac0D4, BudgetedD4 b c → d4Size c ≤ s → d4SupportW c w → d4Width n c →
    ∃ a ∈ cert, evalD4 c a ≠ satOfBits a

/-- **THE NARROWING TRANSPORT AT D4 (PROVEN — the
`resists_descPrice_of_size_budget` analogue):** the description-price budget
admits FEWER circuits than the same size budget (every circuit with
`d4DescPrice ≤ S` has `d4Size ≤ S`, by `d4Size_le_d4DescPrice`), so a
resistance statement at the size budget TRANSPORTS to the finer measure
unchanged — the quantifier narrows, the statement strengthens. -/
theorem resistsD4B_descPrice_of_size (cert : List (List Bool)) (S b w n : Nat)
    (h : ResistsD4B_size cert S b w n) : ResistsD4B_descPrice cert S b w n := by
  intro c hb hdp hsup hwidth
  exact h c hb (le_trans (d4Size_le_d4DescPrice c) hdp) hsup hwidth

/-- **THE CAP-CARRIED UPGRADE AT D4 (PROVEN — the
`resists_descPrice_strengthening` analogue, the banked per-fragment cap
consumed):** a resistance statement at the description-price budget
`s * 2^w` implies the resistance statement at the size budget `s` on the
support-w fragment — the cap `d4DescPrice ≤ d4Size · 2^w` is the banked
load, carried as a hypothesis-shaped constant, NEVER a sum of the ledgers. -/
theorem resistsD4B_upgraded_supportW (cert : List (List Bool)) (s b w n : Nat)
    (h : ResistsD4B_descPrice cert (s * 2 ^ w) b w n) : ResistsD4B_size cert s b w n := by
  intro c hb hsize hsup hwidth
  refine h c hb ?_ hsup hwidth
  have hcap := d4DescPrice_le_two_pow_supportW c w hsup
  exact le_trans hcap (Nat.mul_le_mul hsize (Nat.le_refl _))

/-- **THE BUDGETED D4 CERTIFICATE AT THE SIZE BUDGET** (the certificate-side
of the ≤-form resistance clause). -/
def CertInvD4B_size (b s w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsD4B_size cert s b w n

/-- **THE BUDGETED D4 CERTIFICATE AT THE DESCRIPTION-PRICE BUDGET** (the
certificate-side at the two-ledger measure). -/
def CertInvD4B_descPrice (b S w n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsD4B_descPrice cert S b w n

/-- **THE CERTIFICATE-LEVEL NARROWING (PROVEN):** the size-budget certificate
transports to the description-price budget — the finer quantifier, at the
certificate. -/
theorem certInvD4B_descPrice_of_size (b S w n : Nat) (cert : List (List Bool))
    (h : CertInvD4B_size b S w n cert) : CertInvD4B_descPrice b S w n cert :=
  ⟨h.1, h.2.1, resistsD4B_descPrice_of_size cert S b w n h.2.2⟩

/-- **THE CERTIFICATE-LEVEL CAP-CARRIED UPGRADE (PROVEN):** the
description-price-budget certificate strengthens to the size-budget
certificate on the support-w fragment — the banked cap consumed. -/
theorem certInvD4B_size_upgraded_supportW (b s w n : Nat) (cert : List (List Bool))
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (h : ResistsD4B_descPrice cert (s * 2 ^ w) b w n) : CertInvD4B_size b s w n cert :=
  ⟨hu, hsep, resistsD4B_upgraded_supportW cert s b w n h⟩

/-! #### The DAG class's measure consumption (Block5n's transports APPLIED
at the certificate level) -/

/-- **THE DAG CORRECTED INVARIANT** (the certificate-side of the banked B5N
resistance clause `ResistsDag_size` — the composed-size budget form). -/
def CertInvDag (s n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsDag_size cert s

/-- **THE DAG CERTIFICATE AT THE DESCRIPTION-PRICE BUDGET** (the two-ledger
measure's certificate-side). -/
def CertInvDag_descPrice (S n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsDag_descPrice cert S

/-- **THE DAG NARROWING, APPLIED AT THE CERTIFICATE (PROVEN — Block5n's
`resists_descPrice_of_size_budget` consumed):** the size-budget certificate
transports to the description-price budget. -/
theorem certInvDag_descPrice_of (S n : Nat) (cert : List (List Bool))
    (h : CertInvDag S n cert) : CertInvDag_descPrice S n cert :=
  ⟨h.1, h.2.1, resists_descPrice_of_size_budget cert S h.2.2⟩

/-- **THE DAG CAP-CARRIED UPGRADE, APPLIED AT THE CERTIFICATE (PROVEN —
Block5n's `resists_descPrice_strengthening` consumed):** GIVEN a uniform cap
`descPrice ≤ C · dagSize` (which exists per fragment — Block5n's
`descPrice_le_cap_supportW`), a description-price-budget certificate at
`C · s` strengthens to the size-budget certificate at `s`. The cap is a
stated hypothesis carried per fragment, never a sum of the ledgers. -/
theorem certInvDag_of_descPrice_cap (cert : List (List Bool)) (s C n : Nat)
    (hu : ∀ a ∈ cert, a.length = n) (hsep : MutuallySep cert)
    (hC : ∀ c : Ac0Dag, descPrice c ≤ C * dagSize c)
    (h : ResistsDag_descPrice cert (C * s)) : CertInvDag s n cert :=
  ⟨hu, hsep, resists_descPrice_strengthening cert s C hC h⟩

/-! #### The no-sum discipline, consumed verbatim and extended -/

/-- **THE COMPOSED CLASSES' TWO-LEDGER RECORD (the banked `TwoLedger` shape
consumed):** the D4 description price (BITS) and the action ledger (EVENTS)
held in SEPARATE fields — never summed. -/
def ComposedTwoLedger (c4 : Ac0D4) (L : ActionLedger) : TwoLedger :=
  ⟨d4DescPrice c4, L⟩

/-- The record's description field IS the D4 description price (the
projection pin). -/
theorem composedTwoLedger_description (c4 : Ac0D4) (L : ActionLedger) :
    (ComposedTwoLedger c4 L).description = d4DescPrice c4 := rfl

/-- **THE NO-SUM DISCIPLINE, CONSUMED AND EXTENDED (PROVEN):** the two
ledgers stay mutually non-determining (Block5n's `ledgers_distinct_units`
verbatim), AND the D4 description price is not determined by the gate count
either (the D4 exhibit's two circuits differ at the finer measure while
sharing the gate count 1). No operation in this file combines the units. -/
theorem composed_measure_no_sum :
    (∃ L1 L2 : ActionLedger, ledgerEvents L1 ≠ ledgerEvents L2) ∧
    (∃ c1 c2 : Ac0Dag, descPrice c1 ≠ descPrice c2) ∧
    (∃ c1 c2 : Ac0D4, d4DescPrice c1 ≠ d4DescPrice c2) :=
  ⟨ledgers_distinct_units.1, ledgers_distinct_units.2, d4DescPrices_differ⟩

/-! ### 3. THE POLARITY'S CONSUMPTION: the notref class's errs-directions
discipline at the certificate level -/

/-- **THE NOT-EXTENDED DAG RESISTANCE CLAUSE** (the class's resistance over
the banked B5O encoding, at the gate-count measure `dagSizeN`). -/
def ResistsDagN (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ c : Ac0DagN, dagSizeN c = s → ∃ a ∈ cert, evalDagN c a ≠ satOfBits a

/-- **THE NOT-EXTENDED DAG CORRECTED INVARIANT** (the certificate-side:
uniformity + separation + the resistance over the NOT-extended class). -/
def CertInvDagN (s n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsDagN cert s

/-- **THE LOCALITY THEOREM'S CERTIFICATE FORM (PROVEN — Block5o's
`errs_flip_local` consumed verbatim):** the notref-insertion flips the err
at `a` IFF `a` is DECISIVE for the notref — the errs flip EXACTLY on the
decisive points (both OR halves). -/
theorem cert_notref_locality (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) :
    (evalDagN (notrefVariant c j t hjlen hj) a ≠ evalDagN c a) ↔ decisiveAtN c j a :=
  errs_flip_local c j t a hjlen hj hnc

/-- **THE LOCALITY'S OTHER HALF AT THE CERTIFICATE (PROVEN — Block5o's
`eval_unchanged_off_decisive` consumed):** OFF the decisive points the
insertion changes NOTHING — the errs-set is untouched there. -/
theorem cert_notref_unchanged_off (c : Ac0DagN) (j t : Nat) (a : List Bool)
    (hjlen : j < c.gates.length) (hj : atIdx c.gates j = DagGateN.ref t)
    (hnc : noReadN c.gates j) (hnd : ¬ decisiveAtN c j a) :
    evalDagN (notrefVariant c j t hjlen hj) a = evalDagN c a :=
  eval_unchanged_off_decisive c j t a hjlen hj hnc hnd

/-- **THE POLARITY-AWARE FORM (the falsifier's shape, as a predicate):** for
every notref-insertion whose decisive points cover the certificate, the errs
membership inverts on the WHOLE certificate — the resistance statement's
form is NOT invariant under the insertion. -/
def PolarityAware (cert : List (List Bool)) : Prop :=
  ∀ c c' : Ac0DagN, polarityCollapse c c' cert →
    ∀ a ∈ cert, errsAtN c' a ↔ ¬ errsAtN c a

/-- **THE POLARITY DISCIPLINE HOLDS (PROVEN — Block5o's
`polarity_falsifier_shape` consumed verbatim):** the polarity-aware form
holds for EVERY certificate — it is the falsifier's SHAPE, carried, never a
firing. -/
theorem polarity_aware (cert : List (List Bool)) : PolarityAware cert :=
  fun c c' hcol a ha => polarity_falsifier_shape c c' cert hcol a ha

/-- **THE CERTIFICATE-LEVEL POLARITY DISCIPLINE (PROVEN):** under a polarity
collapse the errs membership inverts on the whole certificate — the mixed
certificates' errs-set machinery reads the COMPLEMENT after the insertion. -/
theorem cert_polarity_discipline (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    ∀ a ∈ cert, errsAtN c' a ↔ ¬ errsAtN c a :=
  polarity_falsifier_shape c c' cert hcol

/-- **THE SET-LEVEL BREAK AT THE CERTIFICATE (PROVEN — Block5o's
`errsSetN_falsifier` consumed):** under a collapse the variant's errs-set IS
the pre-insertion circuit's CLEAN-set — the cover condition's input
silently becomes the complement. -/
theorem cert_polarity_errsSet (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    errsSetN c' cert = cert.filter (fun a => evalDagN c a == satOfBits a) :=
  errsSetN_falsifier c c' cert hcol

/-- **THE ON/OFF-SPLIT BREAK AT THE CERTIFICATE (PROVEN — Block5o's
`polarity_falsifier_onoff` consumed):** under a collapse the ON-point
false-negatives' membership inverts on every ON point and the OFF-point
false-positives' membership inverts on every OFF point — the mixed
certificates' ON/OFF composition INVERTS. -/
theorem cert_polarity_onoff (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) :
    (∀ a ∈ cert, satOfBits a = true → (onErrN c a ↔ ¬ onErrN c' a)) ∧
    (∀ a ∈ cert, satOfBits a = false → (offErrN c a ↔ ¬ offErrN c' a)) :=
  polarity_falsifier_onoff c c' cert hcol

/-- **THE POLARITY-AWARE RESISTANCE FORM, CLEAN-CERTIFICATE CASE (PROVEN —
the falsifier's shape's derived consequence):** a certificate that some
circuit classifies CORRECTLY on every point becomes, after a polarity
collapse, a certificate the variant ERRS on at EVERY point — the resistance
statement's direction INVERTS wholesale. THE HONEST SCOPE: this is the
falsifier's shape carried (whether a collapse fires on any data is a data
question, never claimed — Block5o's open item). -/
theorem polarity_clean_inverts (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert)
    (hclean : ∀ a ∈ cert, evalDagN c a = satOfBits a) :
    ∀ a ∈ cert, errsAtN c' a := by
  intro a ha
  have hdisc := cert_polarity_discipline c c' cert hcol a ha
  rw [hdisc]
  intro hcontra
  exact hcontra (hclean a ha)

/-- **THE POLARITY-AWARE RESISTANCE FORM, ON-POINT CASE (PROVEN):** at an ON
point where the pre-insertion circuit carries a false-negative, the variant
is CLEAN there — the ON-point false-negatives' membership inverts (the
sign's per-point form). -/
theorem polarity_on_err_inverts (c c' : Ac0DagN) (cert : List (List Bool))
    (hcol : polarityCollapse c c' cert) (a : List Bool) (ha : a ∈ cert)
    (hlab : satOfBits a = true) (hE : onErrN c a) : ¬ onErrN c' a :=
  (cert_polarity_onoff c c' cert hcol).1 a ha hlab |>.mp hE

/-- **THE POLARITY-AWARE RESISTANCE PACKAGING:** the NOT-extended class's
resistance clause TOGETHER WITH the polarity discipline — the resistance
statement's form is carried WITH the falsifier's shape alongside (the
polarity-aware form the composed machinery reads). -/
def ResistsDagN_polarity (cert : List (List Bool)) (s : Nat) : Prop :=
  ResistsDagN cert s ∧ PolarityAware cert

/-- **THE PACKAGING ASSEMBLES (PROVEN):** from the NOT-extended certificate,
the resistance clause and the polarity discipline package together — the
polarity-aware form holds unconditionally (it is the falsifier's SHAPE). -/
theorem resistsDagN_polarity_intro (s n : Nat) (cert : List (List Bool))
    (h : CertInvDagN s n cert) : ResistsDagN_polarity cert s :=
  ⟨h.2.2, polarity_aware cert⟩

/-! ### 4. THE UNIFIED STATEMENT: the composed classes' invariant-side,
assembled -/

/-- **THE UNIFIED CERTIFICATE-SIDE OF THE COMPOSED CLASSES:** the budgeted
D4 invariant (Block5m's bite, consumed) + the DAG invariant (Block5h's
class at Block5n's measure, consumed) + the NOT-extended DAG invariant
(Block5o's polarity, consumed) — the three composed forms' certificate
machinery ASSEMBLED.

THE HONEST SCOPE: this is the machinery's ASSEMBLY (the levers' forms
composed — the biconditional below is `Iff.rfl`), NOT a new claim. The
resistance statements are carried PER CLASS (the classes differ — the three
projection theorems extract them separately); no resistance row over any
class is claimed here, and no resistance over the UNION of the classes is
claimed at all. The measures ride the two-ledger form where the transports
banked in Block5n (and their D4 analogues banked here) apply. -/
def CertInvComposed (b s4 sD sN w n : Nat) (cert : List (List Bool)) : Prop :=
  CertInvD4B b s4 w n cert ∧ CertInvDag sD n cert ∧ CertInvDagN sN n cert

/-- **THE ASSEMBLY IS EXACTLY THE CONJUNCTION (PROVEN, definitional):** the
unified form adds NOTHING beyond the three per-class certificate-sides —
the honest scope, pinned. -/
theorem certInvComposed_eq_conj (b s4 sD sN w n : Nat) (cert : List (List Bool)) :
    CertInvComposed b s4 sD sN w n cert ↔
      (CertInvD4B b s4 w n cert ∧ CertInvDag sD n cert ∧ CertInvDagN sN n cert) :=
  Iff.rfl

/-- **THE ASSEMBLY (PROVEN):** the three per-class certificate-sides compose
into the unified form — the integration's content, no more. -/
theorem certInvComposed_assembles {b s4 sD sN w n : Nat} {cert : List (List Bool)}
    (h4 : CertInvD4B b s4 w n cert) (hD : CertInvDag sD n cert)
    (hN : CertInvDagN sN n cert) : CertInvComposed b s4 sD sN w n cert :=
  ⟨h4, hD, hN⟩

/-- **THE UNIFIED FORM'S D4B LEG (PROVEN):** the resistance over the
BUDGETED D4 class, carried separately. -/
theorem certInvComposed_d4B_leg {b s4 sD sN w n : Nat} {cert : List (List Bool)}
    (h : CertInvComposed b s4 sD sN w n cert) : CertInvD4B b s4 w n cert := h.1

/-- **THE UNIFIED FORM'S DAG LEG (PROVEN):** the resistance over the DAG
class, carried separately. -/
theorem certInvComposed_dag_leg {b s4 sD sN w n : Nat} {cert : List (List Bool)}
    (h : CertInvComposed b s4 sD sN w n cert) : CertInvDag sD n cert := h.2.1

/-- **THE UNIFIED FORM'S NOT-EXTENDED DAG LEG (PROVEN):** the resistance
over the NOT-extended class, carried separately. -/
theorem certInvComposed_dagN_leg {b s4 sD sN w n : Nat} {cert : List (List Bool)}
    (h : CertInvComposed b s4 sD sN w n cert) : CertInvDagN sN n cert := h.2.2

/-- **THE UNIFIED FORM AT THE TWO-LEDGER MEASURE:** the D4B leg and the DAG
leg at the description-price budgets (the finer quantifier), the
NOT-extended leg unchanged. -/
def CertInvComposedM (b S4 S sN w n : Nat) (cert : List (List Bool)) : Prop :=
  CertInvD4B_descPrice b S4 w n cert ∧ CertInvDag_descPrice S n cert ∧
    CertInvDagN sN n cert

/-- **THE TRANSPORT INTO THE UNIFIED MEASURE FORM (PROVEN):** from the
size-budget certificate-sides, the narrowing transports (the D4B one banked
here, the DAG one Block5n's, applied) carry both legs to the two-ledger
measure; the NOT-extended leg is carried verbatim. -/
theorem certInvComposedM_of_size {b S4 S sN w n : Nat} {cert : List (List Bool)}
    (h4 : CertInvD4B_size b S4 w n cert) (hD : CertInvDag S n cert)
    (hN : CertInvDagN sN n cert) : CertInvComposedM b S4 S sN w n cert :=
  ⟨certInvD4B_descPrice_of_size b S4 w n cert h4,
    certInvDag_descPrice_of S n cert hD, hN⟩

/-- **THE BANKED LEG'S UNIFIED AVAILABILITY (PROVEN):** A5's S2 receipt
carries the unified form's D4B leg at EVERY budget (the banked
instantiation `certInvD4B_A5`) — the compact receipts are available from
the same S2 receipt. THE HONEST NOTE: the DAG and NOT-extended-DAG legs
have NO banked receipt — their certificate-sides are machinery, not data;
no resistance row is claimed for them. -/
theorem certInvComposed_A5_d4B_leg (b : Nat) :
    CertInvD4B b 1 1 8 A5 := certInvD4B_A5 b

/-! ### 5. THE HONESTY LEDGER (what assembled, what the unified form is,
what stays open) -/

/-!
**WHAT ASSEMBLED (all PROVEN, zero sorries in this file; every piece is a
consumption of a banked lever's form):**

- THE BUDGETED INVARIANT-SIDE (`CertInvD4B`, the transports
  `certInvD4B_of_resistsRich` / `certInvD4B_of_certInvAC0`, the banked
  instantiation `certInvD4B_A5`, the exact-strength datums
  `certInvD4B_b1_iff` / `certInvD4B_zero_on_iff`, and the BITE at the
  certificate level: `CompactReceiptPair` + `compactReceiptPair_exists` /
  `compactReceiptPair_pin` (the 2 < 4 saving instance) + `ReceiptCompact1` +
  `receiptCompact1` (the mirror-compactness) + `certInvD4B_bite`);
- THE MEASURE'S CONSUMPTION (the D4 description price `d4DescPrice` with the
  two-term split `d4DescPrice_eq_leafSum`, the undercount
  `d4Size_le_d4DescPrice`, the per-fragment cap
  `d4DescPrice_le_two_pow_supportW`, the exhibits
  `d4DescPrice_xorD4` / `d4DescPrice_falseGate` /
  `d4DescPrices_differ`; the finer-measure clauses `ResistsD4B_descPrice` /
  `ResistsD4B_size` with both transports
  `resistsD4B_descPrice_of_size` / `resistsD4B_upgraded_supportW`; the
  certificate wrappers `CertInvD4B_size` / `CertInvD4B_descPrice` /
  `CertInvD4B_descPrice_of_size` / `CertInvD4B_size_upgraded_supportW`;
  the DAG consumption `CertInvDag` / `CertInvDag_descPrice` /
  `certInvDag_descPrice_of` / `certInvDag_of_descPrice_cap`; the no-sum
  discipline `composed_measure_no_sum` and the record shape
  `ComposedTwoLedger`);
- THE POLARITY'S CONSUMPTION (`ResistsDagN` / `CertInvDagN`; the locality
  consequences `cert_notref_locality` / `cert_notref_unchanged_off`; the
  falsifier's shape carried `PolarityAware` / `polarity_aware` /
  `cert_polarity_discipline` / `cert_polarity_errsSet` /
  `cert_polarity_onoff`; the polarity-aware resistance forms
  `polarity_clean_inverts` / `polarity_on_err_inverts` /
  `ResistsDagN_polarity` / `resistsDagN_polarity_intro`);
- THE UNIFIED STATEMENT (`CertInvComposed` with the scope pin
  `certInvComposed_eq_conj` (definitional), the assembly
  `certInvComposed_assembles`, the three per-class legs
  `certInvComposed_d4B_leg` / `certInvComposed_dag_leg` /
  `certInvComposed_dagN_leg`, the two-ledger-measure variant
  `CertInvComposedM` with the transport `certInvComposedM_of_size`, and the
  banked D4B leg `certInvComposed_A5_d4B_leg`).

**THE UNIFIED FORM'S SHAPE:** the conjunction of the three per-class
certificate-sides (uniformity + separation + resistance, each over its own
class, at its own measure); the assembly adds no content beyond the
conjunction (pinned definitionally); the resistance is carried PER CLASS
and the classes differ; the measures ride the two-ledger form through the
banked transports.

**THE INTEGRATION'S GAPS (named, not discharged):**
- the DAG and NOT-extended-DAG legs have NO banked resistance receipt —
  their certificate-sides are machinery, not data (Block5n's carried open
  item: no resistance row is claimed at any budget);
- the transports banked here upgrade SIZE-BUDGET clauses to
  DESCRIPTION-PRICE clauses; the banked receipts' EXACT-size quantifier
  (`ResistsD4B` at `d4Size c = s`) is the receipts' own form — the ≤-form
  wrappers are what the transports compose with, and the exact-to-≤ step is
  not claimed;
- the polarity discipline is banked AS A SHAPE: whether a polarity collapse
  fires on any toy window's data is a data question (Block5o's carried open
  item), never claimed here;
- the D4 description price prices ATOMS only (the all-leaf image list) —
  the bond term's honest appearance is the DAG class's (Block5n's
  `descPrice`); a genuinely shared D4-level pricing is not claimed.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
definition above is a FILTER on the receipts, never a claim about SAT or
circuits. A rung that fails is a banked negative.
-/

end B5R
