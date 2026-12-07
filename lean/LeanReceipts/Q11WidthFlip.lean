import LeanReceipts.Statement

/-!
# Q11WidthFlip — THE WIDTH-SENSITIVITY OBSTRUCTION'S CONCRETE KERNEL-CHECKED INSTANCE
(the QUESTION CORPUS's Q11–Q12 pass, CATEGORY 5 — falsifier-first)

Q11's obstruction candidate O4 (the Q5–Q6 lift pass's refuter, now named): the
zero-padding lift of a fixed-width antichecker is VALUE-PRESERVING only for the
DECODABLE points. The FAILED-DECODE points (the F-class of the Q1 census's
three-class provenance) are width-sensitive: the greedy parser's pending constructs
COMPLETE when the window widens, and the completed formula can be SATISFIABLE —
an ON-valued lift of an OFF-role point — breaking the certificate's value partition.

THE CONCRETE INSTANCE (kernel-checked here): the s=12 certificate A12w's OFF point
`1011001001` fails to decode at width 10 (the OR-arm's second argument `01` is
incomplete — the parse returns none, so `satOfBits` is false). Padded by two zeros
(the width-12 lift), the pending AND completes: the decode is ¬(va ∧ va), which IS
satisfiable — `satOfBits` flips to TRUE. The lift of this OFF-role point is an
ON-valued string: the lifted certificate's value partition breaks. MEASURED: 12 of
A12w's 13 failed-decode OFF points flip FALSE → TRUE at width 12/14
(scripts\q1112_falsifier.py, log q1112_falsifier_py.log); all 51 points' width-10
values verified against the kernel-checked `on12_sat`/`off12_unsat` (0 errors).

THE OBSTRUCTION'S PRUNE (what this removes from the closed form's search): the
lift-generator construction is admissible ONLY for F-free (all-points-decodable)
source certificates. The A12w (13 failed-decode points) is NOT lift-compatible —
the s=12 n-uniformity needs a decodable re-extraction (open, priced as a
recipe-variant), not this certificate. The landed n=8 strata (A5w/A6w: fully
decodable; A7w/Cert5w: the decodable majority with the F-class only in Cert5's
OFF11) lift KILLS-verified at n'=9/10/12 (scripts\q56_lifts.py).

THE FALSIFIER MAP'S CONSTRAINT (Q12's first test, the certified cells): the width
boundary is CERTIFIED (w=2 TRUE: datumW2, rung-inert; w=3 FALSE: probeW3_refuted +
falsifierW3_exhibited; the boundary 62 proved) — any proposed closed form's
certificates must be width-2-fragment-realizable through the correspondence ledger
(the landed forms are: the censusClass gates are all support ≤ 2) and must not
claim the certified-FALSE w=3 cell.

NO P=NP OR P!=NP CLAIM. The kernel is the arbiter. Circle.
-/

/-- THE WIDTH-SENSITIVITY FLIP (the concrete kernel-checked obstruction instance):
the failed-decode OFF point `1011001001` has `satOfBits = false` at width 10
(the parse returns none), and its zero-padded width-12 lift — where the pending
AND-completion makes the string decode as ¬(va ∧ va), a satisfiable formula —
has `satOfBits = true`. The OFF-role point's lift is ON-valued: the zero-padding
lift of an F-class-containing certificate breaks the value partition. -/
theorem width_flip_1011001001 :
    satOfBits [true, false, true, true, false, false, true, false, false, true] = false ∧
    satOfBits ([true, false, true, true, false, false, true, false, false, true] ++
               [false, false]) = true := by
  exact ⟨rfl, rfl⟩

#print axioms width_flip_1011001001
