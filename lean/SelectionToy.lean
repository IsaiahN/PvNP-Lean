import Mathlib.Tactic

/-!
# SelectionToy — ROOM GB-1 SELECTION-RULE / FLATTENING-CRITERION MODEL (TOY)

ONE QUESTION: is the selection rule (contact/setup imposing or removing the
ordering axis) a real mechanism at toy grade, and what is the scope of
verdict-preserving flattening?

GRADE: TOY / finite. This file certifies the SHAPE of the mechanism at finite
scale. It fills NO slot, crosses NO grade, and claims NOTHING about any real
reduction, machine model, or P vs NP. Two grades never merged. The kernel is
the arbiter.

## DEFINITIONS (binding, fixed before the build)

- FLATTENING (GB-1 sense) = a STATIC representation of the SAME web (same query
  atoms, same history positions) preserving the verdict for every case in the
  finite class. Concretely here: a fixed query list `L` asked nonadaptively,
  whose flat history `flatHist L O = L.map O` is fed to the SAME output
  (`outC`/`outS`) as the adaptive run. Folding state into nodes (a product web
  `W × S`, or the offline-replay envelope of Run 1495) is RE-MINTING a different
  web, priced in bits, NEVER counted as flattening in this file.
- Run 1495 (`Flattening.lean`) proves envelope+replay flattening for ARBITRARY
  strategies: ask the whole envelope, replay offline, same output. That theorem
  STANDS banked and is NOT re-litigated here. GB-1 asks the STRICTER same-web
  question: can the flat history itself (no offline re-derivation of the next
  query) carry the verdict? The two operations differ; neither subsumes the
  other's name.
- Four measured cases: (1) axis imposed + commuting (`nextC`: the second query
  does not read the first answer); (2) axis removed (flat verdict
  `flatVerdict O = O 0 && O 1`, order-free); (3) axis imposed + order-sensitive
  (`nextS`: the second query reads the first answer); (4) selection absent
  (both verdict predicates asserted WITHOUT a setup tag; the exclusivity
  premise — at most one reading obtains — is an EXPLICIT hypothesis, never
  silently assumed).

## PRICE PROTOCOL (declared before any number)

- BITS = description length of the static list under the declared encoding:
  fixed-width 2 bits per query atom (`Fin 3` code 00/01/10; `bitsOf L =
  2 * L.length`).
- ACTIONS = the adaptive run's query count (the history length), timed.
- Both currencies are reported PER COORDINATE, NEVER SUMMED (Run 1493 grammar).
- Run 1495 envelope bound (`|envelope| ≤ path count × per-path bound`) is
  checked against the toy counts (`envelope_bound_1495shape`).

## STRAIN TEST (stated before any verdict)

CV 1629's edges are PREMISE-DEPENDENCY (a facet's discharge requiring another
facet co-present); commutation here is EXECUTION-STEP independence (the next
query not reading the last answer). The mapping toy-commutation → CV edges is
ABANDONED explicitly: no scope is silently transferred to CI/CV premise edges,
and outcome (a)'s scope stays at toy execution steps only. CV stays UNLANDED.

WHAT IS PROVED (exactly what the file contains): commuting history/verdict
flattening on the same web; flat-verdict agreement with the commuting run and
disagreement with the order-sensitive run at a named witness; NO static list
(length ≤ 3 enumerated exhaustively; length > 3 by length mismatch) reproduces
the order-sensitive history, and no enumerated list reproduces its verdict;
the untagged selection-absent obstruction with the exclusivity premise as an
explicit hypothesis; the price counts and the 1495-shape bound arithmetic.

NAMED GAPS (never claimed): (a) the verdict functions are DECLARED toy verdicts
(`outC` = conjunction of the history; `outS` = its second answer — path-
sensitive by declaration; the history-level obstruction needs no verdict
choice); (b) candidates are lists of length ≤ 3 over the three atoms — the
envelope lengths the 1495 bound prices; (c) nothing asymptotic, nothing about
real reductions, no P/NP claim, route ceiling intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace SelectionToy

/-! ### 0. The mini adaptive model (Flattening-shaped, self-contained) -/

/-- Commuting next-query: the second query (`1`) does not read the first answer. -/
def nextC : List Bool → Option (Fin 3)
  | [] => some 0
  | [_] => some 1
  | _ => none

/-- Order-sensitive next-query: `true` selects atom `1`, `false` selects atom `2`. -/
def nextS : List Bool → Option (Fin 3)
  | [] => some 0
  | [true] => some 1
  | [false] => some 2
  | _ => none

/-- Declared toy verdict of the commuting run: every recorded answer true. -/
def outC (h : List Bool) : Bool := h.all id

/-- Declared toy verdict of the order-sensitive run: the SECOND recorded answer
    (path-sensitive by declaration — flattening scrambles history positions). -/
def outS : List Bool → Bool
  | _ :: b :: _ => b
  | _ => false

/-- The adaptive run by fuel recursion (Flattening's shape, specialised). -/
def runFrom (nx : List Bool → Option (Fin 3)) (O : Fin 3 → Bool) : Nat → List Bool → List Bool
  | 0, h => h
  | n + 1, h =>
    match nx h with
    | none => h
    | some q => runFrom nx O n (h ++ [O q])

/-- The commuting adaptive history (fuel 3; stops after two answers). -/
def histC (O : Fin 3 → Bool) : List Bool := runFrom nextC O 3 []

/-- The order-sensitive adaptive history. -/
def histS (O : Fin 3 → Bool) : List Bool := runFrom nextS O 3 []

/-- The commuting verdict. -/
def verdictC (O : Fin 3 → Bool) : Bool := outC (histC O)

/-- The order-sensitive verdict (axis imposed). -/
def verdictS (O : Fin 3 → Bool) : Bool := outS (histS O)

/-- The static (flat) history of a fixed query list against `O`. -/
def flatHist (L : List (Fin 3)) (O : Fin 3 → Bool) : List Bool := L.map O

/-- THE FLAT VERDICT (axis removed): order-free conjunction over atoms 0 and 1. -/
def flatVerdict (O : Fin 3 → Bool) : Bool := O 0 && O 1

/-- The axis-imposed verdict predicate WITHOUT a setup tag (selection-absent
    case): a plain function of the oracle alone. -/
def adaptVerdict (O : Fin 3 → Bool) : Bool := verdictS O

/-- The setup tag: which reading contact selected. -/
inductive Setup where
  | imposed : Setup
  | removed : Setup
deriving DecidableEq

/-- The tagged verdict: `imposed` selects the adaptive reading, `removed` the
    flat one. The tag is what selection absent lacks. -/
def verdictWith (s : Setup) (O : Fin 3 → Bool) : Bool :=
  match s with
  | .imposed => adaptVerdict O
  | .removed => flatVerdict O

/-- The finite oracle class: all 8 oracles `Fin 3 → Bool`, as an explicit list. -/
def oracleList : List (Fin 3 → Bool) :=
  [ ![false, false, false], ![false, false, true],
    ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true],
    ![true, true, false], ![true, true, true] ]

/-- All lists of exactly `n` query atoms over `Fin 3`. -/
def listsOfLen : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => [0, 1, 2].flatMap (fun q => (listsOfLen n).map (fun l => q :: l))

/-- ALL static candidates of length ≤ 3: 1 + 3 + 9 + 27 = 40 lists. -/
def candidates : List (List (Fin 3)) :=
  listsOfLen 0 ++ listsOfLen 1 ++ listsOfLen 2 ++ listsOfLen 3

/-- The named disagreement witness: flat verdict `false`, order-sensitive
    verdict `true` (second answer is the atom-2 answer `true`). -/
def witnessO : Fin 3 → Bool := ![false, true, true]

/-- BITS under the declared encoding: 2 bits per query atom. -/
def bitsOf (L : List (Fin 3)) : Nat := 2 * L.length

/-- The seven reachable histories of a two-step run over `Bool` (the toy path
    count, matching Flattening's toy tree). -/
def histories7 : List (List Bool) :=
  [[], [true], [false], [true, true], [true, false], [false, true], [false, false]]

/-! ### 1. Commutation / sensitivity, named -/

/-- `nextC` commutes: the second query is the same for both first answers. -/
theorem nextC_commutes : ∀ a b : Bool, nextC [a] = nextC [b] := by decide

/-- `nextS` is order-sensitive: the second query differs by the first answer. -/
theorem nextS_sensitive : nextS [true] ≠ nextS [false] := by decide

/-! ### 2. Case 1: axis imposed + commuting -/

/-- The order-sensitive history in closed form (the `if` IS the selection). -/
theorem histS_form : ∀ O : Fin 3 → Bool,
    histS O = (if O 0 then [O 0, O 1] else [O 0, O 2]) := by
  intro O
  cases h0 : O 0 <;> simp [histS, runFrom, nextS, h0]

/-- **COMMUTING FLATTENS (history):** the adaptive history IS the flat history
    of `[0, 1]` — same web, same positions, every oracle. -/
theorem commuting_hist : ∀ O : Fin 3 → Bool, histC O = flatHist [0, 1] O :=
  fun O => rfl

/-- **COMMUTING FLATTENS (verdict):** the same output function on the flat
    history returns the adaptive verdict, every oracle. -/
theorem commuting_verdict : ∀ O : Fin 3 → Bool,
    verdictC O = outC (flatHist [0, 1] O) :=
  fun O => congrArg outC (commuting_hist O)

/-- ACTIONS (timed): the commuting adaptive run asks 2 queries on every oracle. -/
theorem histC_length : ∀ O : Fin 3 → Bool, (histC O).length = 2 := by
  intro O
  rw [commuting_hist O]
  rfl

/-- ACTIONS (timed): the order-sensitive adaptive run asks 2 queries on every oracle. -/
theorem histS_length : ∀ O : Fin 3 → Bool, (histS O).length = 2 := by
  intro O
  rw [histS_form O]
  cases O 0 <;> rfl

/-! ### 3. Case 2: axis removed (flat verdict) -/

/-- The commuting adaptive verdict IS the flat (order-free) verdict. -/
theorem commuting_eq_flatVerdict : ∀ O : Fin 3 → Bool,
    verdictC O = flatVerdict O := by
  intro O
  cases h0 : O 0 <;> cases h1 : O 1 <;>
    simp [verdictC, outC, histC, runFrom, nextC, flatVerdict, h0, h1]

/-- The order-sensitive verdict is NOT the flat verdict (named witness). -/
theorem flatVerdict_ne_verdictS_witness :
    flatVerdict witnessO ≠ verdictS witnessO := by decide

/-! ### 4. Case 3: axis imposed + order-sensitive (no same-web flattening) -/

/-- **NO STATIC LIST (length ≤ 3) REPRODUCES THE HISTORY:** for every one of
    the 40 candidates some oracle in the finite class separates them. -/
theorem sensitive_no_flat_hist :
    ∀ L ∈ candidates, ∃ O ∈ oracleList, flatHist L O ≠ histS O := by decide

/-- **NO STATIC LIST (length ≤ 3) REPRODUCES THE VERDICT** (declared `outS`). -/
theorem sensitive_no_flat_verdict :
    ∀ L ∈ candidates, ∃ O ∈ oracleList, outS (flatHist L O) ≠ verdictS O := by decide

/-- Length > 3 lists reproduce the history on NO oracle (length mismatch:
    the adaptive history has length 2 everywhere). -/
theorem sensitive_no_flat_hist_long :
    ∀ L : List (Fin 3), 3 < L.length →
      ∃ O ∈ oracleList, flatHist L O ≠ histS O := by
  intro L hL
  refine ⟨![false, false, false], by simp [oracleList], ?_⟩
  intro he
  have hlen := congrArg List.length he
  simp [flatHist, histS_length] at hlen
  omega

theorem candidates_count : candidates.length = 40 := by decide

theorem oracleList_count : oracleList.length = 8 := by decide

/-! ### 5. Case 4: selection absent (untagged predicates; premise explicit) -/

theorem withSetup_imposed : ∀ O : Fin 3 → Bool,
    verdictWith .imposed O = adaptVerdict O := fun O => rfl

theorem withSetup_removed : ∀ O : Fin 3 → Bool,
    verdictWith .removed O = flatVerdict O := fun O => rfl

/-- **SELECTION ABSENT:** no single untagged verdict function equals BOTH the
    axis-imposed and the flat predicates (they disagree at `witnessO`). The
    predicates `adaptVerdict`/`flatVerdict` carry no setup tag — this is the
    superposition, stated without the contact that would select. -/
theorem no_untagged_verdict :
    ¬ ∃ v : (Fin 3 → Bool) → Bool,
      (∀ O : Fin 3 → Bool, v O = adaptVerdict O) ∧
      (∀ O : Fin 3 → Bool, v O = flatVerdict O) := by
  rintro ⟨v, h1, h2⟩
  have e1 := h1 witnessO
  have e2 := h2 witnessO
  rw [e1] at e2
  exact (by decide : ¬ (verdictS witnessO = flatVerdict witnessO)) e2

/-- **THE EXCLUSIVITY PREMISE, EXPLICIT:** IF a tag-free identification of the
    two tagged readings held for every oracle, False would follow (at the
    witness). The premise is this hypothesis argument — stated, never assumed. -/
theorem exclusivity_premise_refused :
    (∀ O : Fin 3 → Bool,
      verdictWith .imposed O = verdictWith .removed O) → False := by
  intro h
  have hw := h witnessO
  rw [withSetup_imposed, withSetup_removed] at hw
  exact (by decide : ¬ (adaptVerdict witnessO = flatVerdict witnessO)) hw

/-! ### 6. Prices (per-coordinate, unsummed) and the 1495 bound arithmetic -/

/-- BITS (declared encoding, 2 per atom): `[0,1]` costs 4, the sensitive
    envelope `[0,1,2]` costs 6, the commuting envelope-with-repetition
    `[0,1,1]` costs 6. Prices, never summed with actions. -/
theorem bits_values :
    bitsOf [0, 1] = 4 ∧ bitsOf [0, 1, 2] = 6 ∧ bitsOf [0, 1, 1] = 6 := by
  decide

/-- The Run 1495 envelope bound in toy counts: `|envelope| ≤ path count ×
    per-path bound` with path count 7 and fuel-bound `3 + 1`. -/
theorem envelope_bound_1495shape :
    ([0, 1, 2] : List (Fin 3)).length ≤ histories7.length * (3 + 1) ∧
    ([0, 1, 1] : List (Fin 3)).length ≤ histories7.length * (3 + 1) := by
  decide

theorem histories7_count : histories7.length = 7 := rfl

/-! ### 7. Capstone (TOY grade stamped) -/

theorem selectionToyReceipt :
    (∀ O : Fin 3 → Bool, histC O = flatHist [0, 1] O) ∧
    (∀ L ∈ candidates, ∃ O ∈ oracleList, flatHist L O ≠ histS O) ∧
    (∀ L ∈ candidates, ∃ O ∈ oracleList, outS (flatHist L O) ≠ verdictS O) ∧
    (∀ O : Fin 3 → Bool, verdictC O = flatVerdict O) ∧
    flatVerdict witnessO ≠ verdictS witnessO ∧
    (¬ ∃ v : (Fin 3 → Bool) → Bool,
      (∀ O : Fin 3 → Bool, v O = adaptVerdict O) ∧
      (∀ O : Fin 3 → Bool, v O = flatVerdict O)) :=
  ⟨commuting_hist, sensitive_no_flat_hist, sensitive_no_flat_verdict,
   commuting_eq_flatVerdict, flatVerdict_ne_verdictS_witness, no_untagged_verdict⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; [propext] is the corridor-clean grade) -/

#print axioms nextC_commutes
#print axioms nextS_sensitive
#print axioms histS_form
#print axioms commuting_hist
#print axioms commuting_verdict
#print axioms commuting_eq_flatVerdict
#print axioms flatVerdict_ne_verdictS_witness
#print axioms sensitive_no_flat_hist
#print axioms sensitive_no_flat_verdict
#print axioms sensitive_no_flat_hist_long
#print axioms candidates_count
#print axioms oracleList_count
#print axioms withSetup_imposed
#print axioms withSetup_removed
#print axioms no_untagged_verdict
#print axioms exclusivity_premise_refused
#print axioms histC_length
#print axioms histS_length
#print axioms bits_values
#print axioms envelope_bound_1495shape
#print axioms histories7_count
#print axioms selectionToyReceipt

#check @selectionToyReceipt

end SelectionToy
