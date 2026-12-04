import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5p
import LeanReceipts.Block5q2
import Mathlib.Tactic

/-!
# B5T / S3-D3 (PIECE B) — THE LOAD-2 LEMMA AT THE INVARIANT CERTS + THE
FALSIFIER'S RE-SCOPE

The SelDag breakdown's Piece B (record/data/seldag_breakdown.json, finding F2),
riding B5Q2's banked machinery verbatim (`CertInvDag`/`ResistsDag`,
`defeatsDag`, `cutReprDag`, the falsifier `dichotomy_half_dies` and its exhibit
`noCutEx`) and the banked bases (`outs_nil_of_size_zero`,
`evalDag_false_of_outs_nil`, `notReach_of_noOuts`, `reachDag_mem_out`,
`houtb`, `cutRestSize`'s filter-count form).

## §A. THE DOMAIN-MISMATCH LEMMA (the falsifier's re-scope)

- **THE ON-POINT LEMMA (`onPoint_of_ResistsDag`).** An invariant cert contains
  an ON point: `ResistsDag` applied to the OUTS-EMPTY size-s witness circuit
  `nilEx s` (s zero-wire constant-FALSE leaves, outs = [] — support 0, width
  vacuous, well-formed at EVERY (w, n), the pre-registered falsifier F-B1's
  cheap form) forces an err point, and an outs-empty circuit is
  constant-FALSE, so the err point's label is TRUE.
- **THE OUTS-EMPTY EXCLUSION (`outsEmpty_not_certCorrect`).** An outs-empty
  circuit is NEVER cert-correct on a cert with an ON point (it errs there).
  So the noCutEx failure mechanism (outs empty → nothing reachable → the cut
  side condition unsatisfiable) can never fire INSIDE SelDag's quantifier.
- **THE EXHIBIT'S CERT FAILS THE RESISTANCE CLAUSE
  (`noCutEx_not_invariant`).** The all-OFF certificate `[zeros 8]` is NOT a
  `CertInvDag` instance: `ResistsDag [zeros 8] s w n` fails for EVERY (s, w, n)
  — the outs-empty constant-FALSE circuit `nilEx s` is cert-correct there
  (its value FALSE matches the all-OFF labels), so the resistance clause's
  ∀ flips. `dichotomy_half_dies`'s exhibit therefore sits OUTSIDE SelDag's
  quantifier — a DOMAIN MISMATCH, not a refutation.
- **THE RE-SCOPE BANKED (`dichotomy_half_dies_rescoped`).** The exhibit keeps
  ALL of its original content (size 3, every-gate-shared, cert-correct, no
  cut representation at rung 2 — the bare-universal reading of load 2 is
  genuinely falsified, the load's NON-VACUITY stays banked) and gains the
  re-scoping conjunct: its cert carries NO `CertInvDag` instance at any (w, n),
  so it never reaches the dichotomy's cert-correct half inside `certInvDag_extend`.

## §B. LOAD 2'S LEMMA (`cutRepr_at_invariant`, the F2 chain formalized)

Given the invariant cert (an ON point exists, via §A) and the cert-correct
(s+1)-gate circuit c:
(i)   c's outs are NONEMPTY — else c is constant-FALSE and errs at the ON
      point, contradicting cert-correctness;
(ii)  an out j is in bounds (`houtb`) and REACHABLE (`reachDag_mem_out`,
      the mem_out base — falsifier F-B3's banked constructor, verbatim);
(iii) S = [j]: `cutRestSize [j] c = s` — the filter-count glue
      (`filter_range_drop_singleton`): the filter drops exactly j from
      `range (s + 1)` (falsifier F-B2's pinned form, re-derived and closed);
(iv)  every member of [j] is j itself, so the reach side condition holds.
Hence `cutReprDag s c` — LOAD 2 CLOSES AS STATED, quantified as it is inside
`CertInvDag`'s hypothesis. The decomposition's honest options (i)/(ii) are
NOT needed for load 2; option (iii) resolves VACUOUSLY-POSITIVE: the noCutEx
class needs NO handling and NO selection inside SelDag's quantifier.

## §C. THE HONESTY

Every lemma consumes the banked definitions VERBATIM (no restatement, no
weakening): the falsifier `dichotomy_half_dies` stays TRUE and stays banked
in B5Q2 — re-scoped, never deleted; its non-vacuity content is preserved as
the bare-universal reading's falsification. There is NO P = NP claim and NO
P != NP claim of any kind here or downstream — every lemma is a filter on
the banked receipts, never a claim about SAT or circuits.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5T

open B5H B5P B5Q2

/-! ### 0. Small helpers (the total reader into a replicate) -/

/-- The in-bounds reader into a `List.replicate` lands on the replicated
value (the `BridgeUnrestricted.atIdx_replicate` form, re-derived here so this
file touches nothing existing). -/
theorem atIdx_replicate_self {α : Type} [Inhabited α] :
    ∀ (k : Nat) (x : α) (j : Nat), j < k → atIdx (List.replicate k x) j = x := by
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

/-! ### 1. THE OUTS-EMPTY WITNESS CIRCUIT (the constant-FALSE top at size s) -/

/-- **THE OUTS-EMPTY WITNESS (`nilEx s`):** `s` zero-wire constant-FALSE
leaves (`cutEx_false.wires = []`), NO designated outputs — the
constant-FALSE top at size exactly s. The falsifier F-B1's cheap form: a
0-wire leaf is banked (`cutEx_false`), so the support bound holds at EVERY w
(support 0 ≤ w) and the width side condition is vacuous (no wires to read). -/
def nilEx (s : Nat) : Ac0Dag :=
  Ac0Dag.mk (List.replicate s (DagGate.leaf cutEx_false)) []
    (fun _ hj => by simp at hj)
    (fun i hi j hj => by
      rw [List.length_replicate] at hi
      rw [atIdx_replicate_self s (DagGate.leaf cutEx_false) i hi] at hj
      exact DagGate.noConfusion hj)

theorem nilEx_outs (s : Nat) : (nilEx s).outs = [] := rfl

theorem nilEx_size (s : Nat) : dagSize (nilEx s) = s := by
  unfold dagSize
  show (List.replicate s (DagGate.leaf cutEx_false)).length = s
  rw [List.length_replicate]

theorem nilEx_support (s w : Nat) : dagSupportW (nilEx s) w := by
  intro G hG
  have hG' : G = DagGate.leaf cutEx_false := (List.mem_replicate.mp hG).2
  subst hG'
  rw [show gateWires (DagGate.leaf cutEx_false) = [] from rfl]
  simp

theorem nilEx_width (s n : Nat) : dagWidth n (nilEx s) := by
  intro G hG i hi
  have hG' : G = DagGate.leaf cutEx_false := (List.mem_replicate.mp hG).2
  subst hG'
  rw [show gateWires (DagGate.leaf cutEx_false) = [] from rfl] at hi
  exact absurd hi (by simp)

/-! ### 2. THE ON-POINT LEMMA (an invariant cert contains an ON point) -/

/-- The label step: a FALSE evaluation against a non-FALSE label forces the
label TRUE. -/
theorem sat_true_of_false_ne {a : List Bool} (h : (false : Bool) ≠ satOfBits a) :
    satOfBits a = true := by
  cases hlab : satOfBits a with
  | false =>
    rw [hlab] at h
    exact absurd rfl h
  | true => rfl

/-- The errs-point → ON-point step at an outs-empty circuit: the err is the
constant-FALSE evaluation against the label, so the label is TRUE. -/
theorem onPoint_of_err_false {cert : List (List Bool)} {c : Ac0Dag}
    {a : List Bool} (ha : a ∈ cert) (hnil : c.outs = [])
    (hne : evalDag c a ≠ satOfBits a) :
    ∃ a' ∈ cert, satOfBits a' = true :=
  ⟨a, ha, sat_true_of_false_ne (fun he => by
    rw [← he] at hne
    rw [evalDag_false_of_outs_nil c a hnil] at hne
    exact hne rfl)⟩

/-- **THE ON-POINT LEMMA (F2's chain, step (a)):** the resistance clause at
ANY rung forces an ON point on the cert — `ResistsDag cert s w n` applied to
the outs-empty size-s witness `nilEx s` (size, support, width side conditions
all close: falsifier F-B1's pre-registered cheap form, 0-wire leaves) forces
an err point, and an outs-empty circuit is constant-FALSE
(`evalDag_false_of_outs_nil`), so the err point's label is TRUE. -/
theorem onPoint_of_ResistsDag (cert : List (List Bool)) (s w n : Nat)
    (h : ResistsDag cert s w n) : ∃ a ∈ cert, satOfBits a = true := by
  obtain ⟨a, ha, hne⟩ := h (nilEx s) (nilEx_size s) (nilEx_support s w)
    (nilEx_width s n)
  exact onPoint_of_err_false ha (nilEx_outs s) hne

/-- The invariant wrapper: a `CertInvDag` cert contains an ON point. -/
theorem onPoint_of_CertInvDag (cert : List (List Bool)) (s w n : Nat)
    (hinv : CertInvDag s w n cert) : ∃ a ∈ cert, satOfBits a = true :=
  onPoint_of_ResistsDag cert s w n hinv.2.2

/-! ### 3. THE OUTS-EMPTY EXCLUSION (the noCutEx mechanism dies inside the
quantifier) -/

/-- **THE OUTS-EMPTY EXCLUSION (F2's chain, step (b)):** an outs-empty
circuit is NEVER cert-correct on a cert with an ON point — it evaluates to
constant FALSE (`evalDag_false_of_outs_nil`) and errs at the ON point. So an
outs-empty circuit never reaches SelDag's cert-correct half, and the
noCutEx failure mechanism (outs empty → nothing reachable → the cut side
condition unsatisfiable) can never fire inside the quantifier. -/
theorem outsEmpty_not_certCorrect (cert : List (List Bool)) (c : Ac0Dag)
    (houtsempty : c.outs = []) (hON : ∃ a ∈ cert, satOfBits a = true) :
    ¬ defeatsDag cert c := by
  intro hdef
  obtain ⟨a, ha, hlab⟩ := hON
  have hpt := hdef a ha
  rw [evalDag_false_of_outs_nil c a houtsempty, hlab] at hpt
  exact Bool.noConfusion hpt

/-! ### 4. THE FILTER-COUNT GLUE (falsifier F-B2's pinned form) -/

/-- **THE SINGLETON-CUT COUNT:** the filter in `cutRestSize [j] c`'s
definition drops EXACTLY the index j from `range n` — its length is n - 1
when j is in bounds. THE HONEST GLUE: F-B2 pre-registered the pinned form
`((List.range n).filter (fun i => !decide (i ∈ S))).length` (from
`noCutEx_no_repr`'s proof term); the form matches verbatim and the count
closes by induction on n. -/
theorem filter_range_drop_singleton (j : Nat) :
    ∀ n : Nat, j < n →
      (List.filter (fun i : Nat => !decide (i ∈ [j])) (List.range n)).length
        = n - 1 := by
  intro n
  induction n with
  | zero => intro hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro hj
    have hsplit : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    rw [hsplit, List.filter_append, List.length_append]
    by_cases hnj : n = j
    · -- j is the LAST index: the filter keeps all of `range n`, drops n
      have hpn : decide (n ∈ [j]) = true := by
        simp only [List.mem_singleton, decide_eq_true_eq]
        exact hnj
      have hdrop : List.filter (fun i : Nat => !decide (i ∈ [j])) [n] = [] := by
        simp [List.filter, hnj]
      rw [hdrop, List.length_nil]
      have hall : ∀ i ∈ List.range n, (!decide (i ∈ [j])) = true := by
        intro i hi
        have hilt : i < n := List.mem_range.mp hi
        cases hd : decide (i ∈ [j]) with
        | false => rfl
        | true =>
          rw [decide_eq_true_eq] at hd
          rw [List.mem_singleton] at hd
          exact absurd (hd.trans hnj.symm) (by omega)
      rw [List.filter_eq_self.mpr hall, List.length_range]
      omega
    · -- j < n: the filter drops j from `range n` (the ih) and keeps n
      have hjn : j < n := by omega
      rw [ih hjn]
      have hpn : decide (n ∈ [j]) = false := by
        simp only [List.mem_singleton, decide_eq_false_iff_not]
        exact hnj
      have hkeep : List.filter (fun i : Nat => !decide (i ∈ [j])) [n] = [n] := by
        simp [List.filter, hnj]
      rw [hkeep, List.length_singleton]
      omega

/-! ### 5. LOAD 2'S LEMMA (the F2 chain formalized: it closes AS STATED) -/

/-- **LOAD 2'S LEMMA (`cutRepr_at_invariant`, PROVEN — the decomposition's F2
finding, kernel-checked):** every cert-correct (s+1)-gate DAG circuit admits
a cut representation at rung s, GIVEN the invariant cert. THE CHAIN:
(i)   the outs are NONEMPTY — else the circuit is constant-FALSE and errs at
      the invariant cert's ON point (`outsEmpty_not_certCorrect`), a
      contradiction with cert-correctness;
(ii)  an out j is in bounds (`houtb`) and REACHABLE (`reachDag_mem_out`,
      falsifier F-B3's banked mem_out constructor, verbatim);
(iii) the cut S = [j] has EXACTLY s non-cut gates:
      `cutRestSize [j] c = s` — the filter drops exactly j from
      `range (s+1)` (`filter_range_drop_singleton`; falsifier F-B2's pinned
      form, closed);
(iv)  every member of [j] is j itself, so the reach side condition holds.
Hence `cutReprDag s c`: LOAD 2 CLOSES AS STATED, quantified as it is inside
`CertInvDag`'s hypothesis — no scope narrowing (option (i)), no restatement
(option (ii)); the noCutEx class (option (iii)) resolves VACUOUSLY-POSITIVE
and needs NO handling inside the quantifier. -/
theorem cutRepr_at_invariant (cert : List (List Bool)) (s w n : Nat)
    (hinv : CertInvDag s w n cert) (c : Ac0Dag)
    (hsize : dagSize c = s + 1) (hcertcorrect : defeatsDag cert c) :
    cutReprDag s c := by
  have hlen : c.gates.length = s + 1 := hsize
  cases hout : c.outs with
  | nil =>
    -- (i) the outs-empty case dies at the ON point
    exact absurd hcertcorrect (outsEmpty_not_certCorrect cert c hout
      (onPoint_of_CertInvDag cert s w n hinv))
  | cons j os =>
    have hj : j ∈ c.outs := by
      rw [hout]
      exact List.mem_cons_self
    have hjb : j < c.gates.length := c.houtb j hj
    refine ⟨[j], ?_, fun k hk => ?_⟩
    · -- (iii) the size bookkeeping: the filter drops exactly j
      have hcut : cutRestSize [j] c = s := by
        rw [show cutRestSize [j] c =
          (List.filter (fun i : Nat => !decide (i ∈ [j]))
            (List.range c.gates.length)).length from rfl,
          hlen, filter_range_drop_singleton j (s + 1) (by omega)]
        omega
      exact hcut
    · -- (ii)+(iv) the reach side condition: [j]'s only member is the out j
      rw [List.mem_singleton] at hk
      subst hk
      exact reachDag_mem_out c _ hj

/-- The SelDag-consumption form: at any `CertInvDag` instance, the step's
load-2 clause `SelDagObl`'s second conjunct HOLDS (the load the selection
must supply is cut-representability's CERT-CORRECT half — the full clause is
selDag's, untouched here). -/
theorem selDagObl_load2_of_CertInvDag (s w n : Nat) (cert : List (List Bool))
    (p : List Bool) (hinv : CertInvDag s w n cert) :
    ∀ c : Ac0Dag, dagSize c = s + 1 → defeatsDag cert c → cutReprDag s c :=
  fun c hsize hcor => cutRepr_at_invariant cert s w n hinv c hsize hcor

/-! ### 6. THE FALSIFIER'S RE-SCOPE (a domain mismatch, not a refutation) -/

/-- **THE ALL-OFF CERTIFICATE RESISTS NOTHING (`zeros8_not_resists`):**
`ResistsDag [zeros 8] s w n` FAILS for EVERY (s, w, n) — the outs-empty
constant-FALSE witness `nilEx s` is cert-correct on the all-OFF certificate
(FALSE against FALSE at every point), so the resistance clause's ∀ flips.
THE MECHANISM, stated honestly: the constant-FALSE circuit is CERT-CORRECT
on the all-OFF cert — the invariant cert is the one that EXCLUDES it (its ON
point), and [zeros 8] has NO ON point. -/
theorem zeros8_not_resists (s w n : Nat) : ¬ ResistsDag [zeros 8] s w n := by
  intro h
  obtain ⟨a, ha, hne⟩ := h (nilEx s) (nilEx_size s) (nilEx_support s w)
    (nilEx_width s n)
  refine absurd ?_ hne
  rw [List.mem_singleton.mp ha, evalDag_false_of_outs_nil _ _ (nilEx_outs s),
    sat_zeros8]

/-- **THE DOMAIN-MISMATCH LEMMA (PROVEN):** the noCutEx exhibit's certificate
`[zeros 8]` FAILS the resistance clause at the exhibit's own parameters
(dagSize 3, the falsifier's w = 1, n = 8) — the cert carries NO `CertInvDag`
instance, so the exhibit sits OUTSIDE `SelDag`'s quantifier (SelDag ranges
only over certs with `CertInvDag s w n cert`). -/
theorem noCutEx_not_invariant : ¬ ResistsDag [zeros 8] 3 1 8 :=
  zeros8_not_resists 3 1 8

/-- The exhibit's cert carries NO `CertInvDag` instance at ANY (w, n) — the
resistance clause (the invariant's third conjunct) fails. -/
theorem noCutEx_cert_not_CertInvDag (w n : Nat) : ¬ CertInvDag 2 w n [zeros 8] := by
  rintro ⟨_, _, hres⟩
  exact zeros8_not_resists 2 w n hres

/-- **THE FALSIFIER'S RE-SCOPE, BANKED (PROVEN, `dichotomy_half_dies` kept
and re-scoped):** the every-gate-shared, outs-empty exhibit `noCutEx` KEEPS
its full banked content — size 3, every-gate-shared, CERT-CORRECT on the
all-OFF certificate, and NO cut representation at rung 2 (the BARE-UNIVERSAL
reading of load 2 is genuinely falsified; the load's NON-VACUITY stays
banked) — AND its certificate is OUTSIDE the quantifier: `[zeros 8]` carries
NO `CertInvDag` instance at any (w, n), because the resistance clause fails
there. A DOMAIN MISMATCH, not a refutation: the exhibit never reaches the
dichotomy's cert-correct half inside `certInvDag_extend`, so it does NOT
obstruct SelDag's load 2. THE FALSIFIER STAYS TRUE AND STAYS BANKED in B5Q2;
nothing is weakened or deleted here. -/
theorem dichotomy_half_dies_rescoped :
    ∃ (cert : List (List Bool)) (w n : Nat) (c : Ac0Dag),
      dagSize c = 3 ∧ dagSharedWires c.gates ∧
      (∀ a ∈ cert, evalDag c a = satOfBits a) ∧
      ¬ cutReprDag 2 c ∧
      ¬ CertInvDag 2 w n cert := by
  refine ⟨[zeros 8], 1, 8, noCutEx, noCutEx_size, noCutEx_shared, ?_,
    noCutEx_no_repr, noCutEx_cert_not_CertInvDag 1 8⟩
  intro a ha
  rw [List.mem_singleton] at ha
  rw [ha, noCutEx_eval, sat_zeros8]

/-- The non-vacuity content, preserved: the BARE-universal reading of load 2
(over arbitrary certificates) is genuinely falsified — `dichotomy_half_dies`'s
exact statement, re-derived from the re-scoped form so the ledger shows the
falsifier's surviving content explicitly. -/
theorem dichotomy_half_dies_bare_universal :
    ∃ (cert : List (List Bool)) (w n : Nat) (c : Ac0Dag),
      dagSize c = 3 ∧ dagSharedWires c.gates ∧
      (∀ a ∈ cert, evalDag c a = satOfBits a) ∧
      ¬ cutReprDag 2 c := by
  obtain ⟨cert, w, n, c, h1, h2, h3, h4, _⟩ := dichotomy_half_dies_rescoped
  exact ⟨cert, w, n, c, h1, h2, h3, h4⟩

/-! ### 7. THE HONESTY LEDGER (what closed, what is banked, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE ON-POINT LEMMA (`onPoint_of_ResistsDag`, + the `CertInvDag` wrapper
  `onPoint_of_CertInvDag`): an invariant cert contains an ON point — the
  outs-empty witness `nilEx s` (zero-wire constant-FALSE leaves, outs = [])
  satisfies every side condition of the resistance clause at EVERY (s, w, n)
  (falsifier F-B1's cheap form: the 0-wire leaf `cutEx_false` is banked);
- THE OUTS-EMPTY EXCLUSION (`outsEmpty_not_certCorrect`): an outs-empty
  circuit is NEVER cert-correct on a cert with an ON point — the noCutEx
  failure mechanism cannot fire inside SelDag's quantifier;
- THE FILTER-COUNT GLUE (`filter_range_drop_singleton`): the cut `[j]`'s
  size bookkeeping `cutRestSize [j] c = s` at `dagSize c = s + 1`, j in
  bounds — falsifier F-B2's pinned filter-count form, closed;
- LOAD 2'S LEMMA (`cutRepr_at_invariant`, + the SelDagObl-consumption form
  `selDagObl_load2_of_CertInvDag`): EVERY cert-correct (s+1)-gate DAG circuit
  admits a cut representation at rung s, given the invariant cert —
  LOAD 2 CLOSES AS STATED (falsifier F-B3's mem_out base consumed verbatim);
- THE FALSIFIER'S RE-SCOPE (`zeros8_not_resists`, `noCutEx_not_invariant`,
  `noCutEx_cert_not_CertInvDag`, `dichotomy_half_dies_rescoped`,
  `dichotomy_half_dies_bare_universal`): the exhibit's all-OFF certificate
  `[zeros 8]` fails the resistance clause at EVERY (s, w, n), so the exhibit
  sits OUTSIDE SelDag's quantifier — a DOMAIN MISMATCH, not a refutation;
  the falsifier stays TRUE and stays banked (B5Q2's `dichotomy_half_dies`
  is consumed verbatim here), re-scoped: it falsifies only the
  BARE-UNIVERSAL reading of load 2 and banks the load's NON-VACUITY.

**WHAT STAYS OPEN (carried, never claimed):**

- `SelDag`'s DISCHARGE — load 1's supply (the misclassification clause / the
  restated one-clause obligation) is the decomposition's Piece A, untouched
  here; this file banks Piece B only;
- the noCutEx-class circuits' fate OUTSIDE invariant certs (e.g. on the
  all-OFF cert) is untouched — they are simply not in the quantifier's
  domain at the invariant certs.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
lemma above consumes the banked definitions verbatim and is a filter on the
receipts, never a claim about SAT or circuits.
-/

end B5T
