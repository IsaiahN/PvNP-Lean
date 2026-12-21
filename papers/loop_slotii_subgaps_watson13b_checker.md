# WATSON loop 13b (checker track) - Filler-property checker readiness (after v17, 97a9d5c7)

Status: DESIGN ONLY. No filler exhibited, no existence claimed. Concrete-property
exhibits already in lean/SlotIIAtom.lean are cited as patterns, never as filler.

QUESTION: What exactly must a filler-property checker instantiate to discharge
TMConstructivePoly at OCode grade, and what must a TM2ClockedIn-style machine
show at TM2 grade, so that the remaining work is a checkable obligation list
rather than a predicate-level residue?
Effect terms: a checker offered at the wrong grade (any-fuel TMConstructive,
or TM2 simulation without a polynomial bound, or a TM2 machine with no output
convention) leaves RR constructivity unpaid while appearing paid; an honest
obligation list converts the residue into named lemmas, each either already
proved or marked NEW.

DOMAIN CENSUS: D2 checker at TM grade, readiness sub-gap (actors: OCode
checkers, Nat.Partrec.Code checkers, Polynomial Nat fuel bounds, TM2 machines
over finite alphabets; currency: predicate strength vs exhibit effort; anchor:
TMConstructivePoly at SlotIIAtom.lean:3055-3060, FormalPapers
TM2ComputableInPolyTime shape as recorded in loop 13). D1 simulation and D3
existence unchanged from loop 13; this pass works D2 only, in parallel track.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers TM2 semantics (read loops 2-3, pinned in-tree): BoolOracleFinTM2
  output-in-time shape corroborates the TM2ClockedIn predicate form below.
  Prediction: a TM2-grade constructivity predicate still needs its own output
  and time conventions; none exists in SlotIIAtom.lean yet. Corroborates the
  NEW marking on obligations T3-T4 below.
- Mathlib Nat.pair_lt_max_add_one_sq (used at SlotIIAtom.lean:3075,3080):
  pair values are quadratically bounded in s = c.1 + c.2, applied twice to
  reach the quartic bound. Prediction: any OEvalnQ fuel proof must dominate
  Nat.pair c.1 c.2 plus a recursion measure; the pair bound converts that to
  a polynomial in s. Corroborates obligation O2/O3 route A below.

## 1. OCode grade: discharge obligation for TMConstructivePoly

The predicate (SlotIIAtom.lean:3055-3060) is:

  TMConstructivePoly S := exists (chk : OCode) (p : Polynomial Nat),
    forall c : Cost, exists (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q) AND (out = 0 iff S.Qb c = true)

A filler checker exhibit must instantiate all of:

- O1 (code): a concrete chk : OCode. The oracle is fixed to the empty oracle
  in the predicate, so chk may formally contain query nodes; but see O5.
- O2 (bound): a concrete p : Polynomial Nat, with fuel p.eval (c.1 + c.2).
  Input size is s = c.1 + c.2, not Nat.pair c.1 c.2 and not |enc c|.
- O3 (termination at bound): for every c, OEvalnQ at fuel p.eval s on input
  Nat.pair c.1 c.2 returns some (out, q). OEvalnQ guards every clause with
  guard (n <= k) (SlotIIAtom.lean:508-522 et seq.), so the proof must show
  p.eval s exceeds both the pair input and a recursion measure (the
  addCode pattern: Nat.pair a (Nat.pair b (a+b)) < k, SlotIIAtom.lean:1817-1819).
- O4 (correctness): out = 0 iff S.Qb c = true, for every c : Cost.

Existing bridges that can carry O3-O4 (no new proof needed to USE them):
- embed_evalnQ_fst_eq_evaln (SlotIIAtom.lean:1198): for chk = OCode.embed m,
  OEvalnQ value projection equals Nat.Partrec.Code.evaln m, for any oracle.
- queryFree_evalnQ_fst_eq_evaln_erase (SlotIIAtom.lean:1420): for any
  query-free OCode chk, OEvalnQ at the empty oracle projects to
  evaln chk.erase (erase at SlotIIAtom.lean:1409). This extends the embed
  bridge to hand-written query-free OCode checkers.
- TMConstructivePoly.toTMConstructive (SlotIIAtom.lean:3062): the poly
  predicate implies the any-fuel predicate TMConstructive (def at
  SlotIIAtom.lean:1012-1015). One direction only; no converse is in file.
- tmConstructivePoly_zeroPair (SlotIIAtom.lean:3067): the worked exhibit.
  Route: chk = OCode.embed addCode, p = (2*(X+1)^2+1)^2+1, evaln_addCode
  (SlotIIAtom.lean:1817) for correctness, Nat.pair_lt_max_add_one_sq twice
  (SlotIIAtom.lean:3072-3101) for the fuel bound.

NEW lemmas a filler exhibit would need (stated, not proved this pass):
- N1 (poly of_code bridge): TMConstructive.of_code (SlotIIAtom.lean:1356)
  and TMConstructive.of_eval_code (SlotIIAtom.lean:1600) deliver only
  TMConstructive at an arbitrary bound function. There is no
  TMConstructivePoly.of_code in file. Required new lemma shape: a
  Nat.Partrec.Code m with, for all c, evaln (p.eval (c.1+c.2)) m
  (Nat.pair c.1 c.2) = some out and (out = 0 iff Qb c), conclude
  TMConstructivePoly S. Proof route is mechanical via embed bridge above
  (mirror of SlotIIAtom.lean:1362-1370), but it is NOT in file; do not cite
  of_code as discharging the poly grade.
- N2 (query-free side condition): if chk is a hand-written OCode (not an
  embed image), route via erase needs chk.queryFree = true (def
  SlotIIAtom.lean:1078; embed case OCode.queryFree_embed SlotIIAtom.lean:1089).
  For a concrete chk this is a decidable check (rfl/decide after unfolding),
  but the exhibit must state and prove it. If chk contains query, erase maps
  query to zero (SlotIIAtom.lean:1414) and the erase bridge is unsound for
  that chk; the exhibit must then prove O3 directly at the empty oracle.
- N3 (fuel invariant for the filler's own recursion): if chk uses prec or
  rfind' (SlotIIAtom.lean:487-488), the exhibit needs an evaln_addCode-style
  invariant: a measure decreasing in fuel with all guards discharged from
  pair monotonicity (pair_le_pair' SlotIIAtom.lean:1801 is the pattern lemma).
  No generic fuel-bound theorem for arbitrary codes exists in file.
- N4 (Qb shape input): O4 is only as hard as S.Qb. For a filler, Qb must be
  given as a structure field with the bounded-violator property (see loop
  13b candidate record); the checker proof must unfold that Qb definition.
  No checker proof can precede the Qb definition; this is the D3 dependency,
  not a D2 gap.

## 2. TM2 grade: what a TM2ClockedIn-style machine must show

Existing TM2 toolkit in file:
- TM2ClockedIn (SlotIIAtom.lean:849-852): exists L', Nonempty
  (BoolOracleTM2OutputsInTime O tm L (some L') t). Monotone in t
  (TM2ClockedIn.mono SlotIIAtom.lean:854).
- TM2QueryFree (SlotIIAtom.lean:828) and TM2QueryFree.step_independent
  (SlotIIAtom.lean:831); clockedIn_transfer (SlotIIAtom.lean:863) transfers
  clocking across oracles for query-free machines.
- stepAuxQ (SlotIIAtom.lean:897) with projection stepAuxQ_fst
  (SlotIIAtom.lean:915) and tmStepQ_fst (SlotIIAtom.lean:998): statement-level
  query counting agrees with the real step on the first component.
  stepAuxQ_count_zero_of_queryFree (SlotIIAtom.lean:948): query-free
  statements count zero. Whole-machine query-count equivalence beyond
  statement level is explicitly still open (SlotIIAtom.lean:883-884).
- Simulation exhibits: tm2_zero_sim (SlotIIAtom.lean:1681), tm2_succ_sim
  (SlotIIAtom.lean:1772), tm2_comp_succ_succ_sim (SlotIIAtom.lean:2334),
  tm2_checker_zeroPair (SlotIIAtom.lean:2042), tm2_eqChecker_sim
  (SlotIIAtom.lean:2699), tm2_leChecker_sim (SlotIIAtom.lean:2952). All are
  tm2Run equalities at the empty oracle on unary inputs, proved by phase
  induction. None is stated via TM2ClockedIn.

A TM2-grade filler checker must instantiate:
- T1 (machine): a concrete tm : Turing.BoolOracleFinTM2. Fintype fields are
  mandatory (baseTM2 at SlotIIAtom.lean:1653 is the Fin 2 pattern;
  eq/le checkers use Fin 3, SlotIIAtom.lean:2536,2790).
- T2 (encoding): a fixed encoding enc(c) on the input stack k0. The three
  exhibits use replicate c.1 1 ++ [0] ++ replicate c.2 1 (unary, separator 0).
  Any other encoding must be stated; TM2ClockedIn alone does not fix one.
- T3 (time bound; NEW predicate choice): t(c) in TM2ClockedIn. Choices:
  (a) p.eval (c.1 + c.2), matching TMConstructivePoly exactly, or
  (b) p.eval |enc c| = p.eval (c.1 + c.2 + 1) for the unary encoding.
  For unary encodings (a) and (b) differ by a shift and are interconvertible
  by polynomial composition, but no conversion lemma is in file. The exhibit
  must pick one and, if claiming equivalence with OCode grade, prove the
  shift lemma (NEW).
- T4 (output correctness; NEW predicate choice): TM2ClockedIn only asserts
  existence of some reachable L' within time t. It does not state that L'
  encodes the verdict. The exhibits supply the missing content as tm2Run
  equalities to a halt configuration pushing [0] iff the property holds
  (tm2_checker_zeroPair SlotIIAtom.lean:2042-2047 is the clean form).
  Note eq/le halt configurations carry a counter residue (eqHaltCfg
  SlotIIAtom.lean:2559, leHaltCfg SlotIIAtom.lean:2813), so a filler claim
  must specify which component is the verdict and ignore or clear residue.
  Required new form: either a tm2Run simulation equality, or OutputsInTime
  plus a determinism/uniqueness lemma for tm (neither is in file).
- T5 (oracle discipline): if oracle transfer is claimed, TM2QueryFree tm
  (every label query-free) is the hypothesis that makes
  clockedIn_transfer applicable. Querying machines owe a stepAuxQ
  whole-run count theorem (NEW, see open note at SlotIIAtom.lean:883-884).
- T6 (phase proof): one-step lemmas plus induction on the two unary counts,
  following checkerTM2_phase_a/b (SlotIIAtom.lean:1983,2010) or
  eqChkTM2_phase_a/b (SlotIIAtom.lean:2635,2665) patterns. Steps must sum
  to t(c) exactly or be bounded by monotonicity (TM2ClockedIn.mono).

Missing bridges at TM2 grade (named, not claimed):
- B1: no TM2ConstructivePoly predicate exists in file. T1-T6 are a design
  for one, not a definition in SlotIIAtom.lean.
- B2: no OCode-to-TM2 compilation for pair/comp/prec/rfind' in general.
  Only zero, succ, succ-succ instances (SlotIIAtom.lean:1681,1772,2334).
  translateCode (SlotIIAtom.lean:2417) covers zero/succ/comp only;
  left/right/pair/prec/rfind' translate to none, with eval agreement proved
  for the covered fragment (eval_translateCode SlotIIAtom.lean:2429).
  So an OCode checker does NOT automatically yield a TM2 checker.
- B3: no TM2-to-OCode bridge. TM2ClockedIn does not imply TMConstructive
  or TMConstructivePoly by any theorem in file.
- B4: input-size mismatch: OCode fuel is bounded against Nat.pair c.1 c.2
  (quadratic in s), TM2 time against unary length s+1 (linear in s).
  Both are polynomial in s, but the conversion (pair bound one way,
  unary simulation cost the other) is per-exhibit work, not a lemma.

VERDICT (from the figures), increment taken this pass:
- D2 at OCode grade is now a closed obligation list: O1-O4, with existing
  bridges embed_evalnQ_fst_eq_evaln, queryFree_evalnQ_fst_eq_evaln_erase,
  toTMConstructive; NEW items N1 (poly of_code), N2 (query-free check),
  N3 (fuel invariant), N4 (Qb definition, D3-owned). Fig 6 :32: the zero-pair
  instrument already returns something at poly grade; the filler checker is
  an improvement of that instrument, not a new description.
- D2 at TM2 grade is specified but not predicated: T1-T6 with NEW predicate
  choices T3/T4 and missing bridges B1-B4. Fig 8 :40-42: TM2 constructivity
  for a filler is unreachable-at-budget (no predicate, no compilation), not
  underivable; the budget item is B2/B3, named above.
- Remaining blocked on existence: a filler Qb (D3) to check, its cost
  functions to check it against, and the general TM2 compilation (B2,
  owned by the parallel TM2 simulation track).

Closures searched: SlotIIAtom.lean header and sections 9, 11-25 in full;
docs/slot_ii_atom.html Gaps that remain; loops 5, 6, 13 records. No P=NP or
P not equal NP claim; no circuit lower bound attempted or banked.
