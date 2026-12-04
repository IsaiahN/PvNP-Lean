import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5d
import LeanReceipts.Block5j
import LeanReceipts.Block5l
import Mathlib.Tactic

/-!
# B5W — THE S0 ROUTE B'S DISCHARGE AT ITS VIABLE SAMPLED WINDOWS

The DNF-class intersection's banked empirical verdict
(record/data/dnf_intersection.json, per d_checker_results.json's recorded-cover
rungs) consumed into Lean — the parallel prep the step-2/3 ladder needs; the
shape mirrors Block5q's S2 consumption (B5Q was IN FLIGHT at generation time,
readable but not built; the mirrored shapes are B5L/B5J/B5C's — the filters,
the lift, the selection-rule chain, the per-window schema). An INDEPENDENT
file: nothing existing is touched.

THE BANK'S VERDICT, RE-DERIVED AND BANKED (the generator
LeanReceipts/scripts/gen_block5w.py re-derives every count and verdict from
the two banks with its own reimplementation of Statement.lean's toy
semantics — termSat / dnfVal / satOfBits / bitsOf — and exits 1 on any
mismatch): the FULL reading (ALL 3^n single patterns as heads over the whole
≤s-term pattern restpool) has an EMPTY intersection at EVERY one of the 11
sampled rungs — the banked negative; the S2 negative generalizes to S0 (the
gap is selection-mechanism-shaped). The NEW/REPAIR reading (the rung's
RECORDED terms as heads — the loop's own terms; at the viable rungs the
recorded new_terms pool = the recorded repair_terms pool = the rung's cover
terms, generator-checked) is NONEMPTY at 7 of the 11 rungs: the S0 Route B
is VIABLE at the sampled windows s ≤ 3, BUDGET-FRAGILE at s ≥ 4.

WHAT BANKS HERE (zero sorries):

1. THE FINITE-CLASS FORM: the DNF-class windows' deduped census classes at
   the NEW/REPAIR-viable rungs (s ≤ 3) emitted as explicit Lean data — the
   recorded heads pool (`headsN_S`), the FINAL-STEP cover (`coverFSN_S`), the
   entering cert (`certN_S` = the run's A minus its last point), the pick
   (`pN_S` = the intersection's first point) and the intersection point list
   (`interIdxN_S`, the banked datum as literals) — with the kernel-checked
   well-formedness (full-width heads, uniform + distinct cert, the counts),
   the cover's correctness on the entering cert, the pick's errs/freshness,
   the pick's intersection membership, and the whole emitted intersection's
   errs + freshness (every point errs the FINAL-STEP cover and is fresh) —
   ALL by `decide` over Statement.lean's own definitions;
2. THE DNF MIRRORS (all PROVEN): `errsPointsD` / `allPairErrPointsD` (the
   computable filters, B5L's mirrors over B5J's complete enumeration),
   `MisclassAtPD` (the S0 misclassification obligation = B5C.certInvC_extend's
   `hF` load at a fixed point, pinned definitional),
   `misclassD_of_allErr_member` (THE BANKED CHAIN's DNF mirror —
   B5L.misclassP_of_allErr_member's mechanism: the intersection membership +
   the sample's completeness ⟹ the misclassification), the heads-restricted
   datum form `MisclassAtPH` + the window lift `misclassPD_of_heads_datum`
   (the datum + the heads-completeness ⟹ the FULL clause), the freshness
   derivation `errs_not_in_certD` (B5J.errs_not_in_cert's DNF mirror — never
   assumed), the selection-rule chain `IntersectNonemptyD` /
   `constructive_sel_from_intersectionD` (B5L's mirrors), and the per-window
   schema `routeB_window_step_DNF` / `trackInvC_step_window_DNF`
   (B5Q.routeB_window_step's DNF mirror);
3. THE PER-WINDOW S0 ROUTE B CLOSURES: at each of the SIX emitted viable
   windows (n, s) ∈ {(8,2), (8,3), (10,2), (10,3), (12,2), (12,3)}: the
   banked NEW/REPAIR intersection's nonemptiness (the emitted literals) +
   the two named loads (`DnfDatumN_S` — the bank's exact enumeration: every
   (F)-pair errs at the pick; `HeadsCompleteN_S` — every (F)-pair's head is
   recorded) ⟹ the misclassification at the entering point (via the lift) ⟹
   the step closes (`routeB_winN_S`, `trackInvC_winN_S`). The FRESHNESS and
   LENGTH halves are PROVEN (kernel-checked), never hypotheses;
4. THE HONEST SCOPE: the schema form (the per-window discharge, never the
   uniform claim — `DnfWindows` + `schemaD_receipts` + `schemaD_not_uniform`,
   B5S.schema_not_uniform's discipline); the FULL reading's emptiness stated
   as the honest counterweight (`full_empty_all` — the gap is
   selection-mechanism-shaped); the dodge structure named (the pattern class
   HAS the constant-TRUE term and HAS NO constant-FALSE term — the general
   Lean class's constant-FALSE members are the length-mismatched terms,
   excluded from the pattern form — kernel-checked; the dodgers at the
   windows are the silent head/rest pairs at the OFF-labeled errs points; the
   dodge-free corner is the singleton ON certificate cert = {p}; the loop's
   computed firstErr is DODGED at every sampled rung — `firstErr_dodged_all` —
   so the pick rides the intersection, never the first); the budget-fragile
   rungs s ≥ 4 named and NOT claimed (`FragileRungs`); NO P vs NP claim
   anywhere.

THE HONESTY: the emitted class = the bank's deduped per-rung data (the
generator's provenance carried + the kernel-checked defining properties);
the window limits stated; the schema form honest (the per-window banking,
not the uniform claim); out of window: B5C.CertInvC's resistance clause
quantifies over ALL s-term DNFs (any term width — the general class), larger
n, asymptotics — the forms here are the window's own class, exactly as the
bank states. Every new theorem is kernel-checked or precisely-named; the two
named loads per window are HYPOTHESES, never discharged by trickery. A rung
that fails is a banked negative. **There is NO P = NP claim and NO P ≠ NP
claim of any kind here or downstream. NO P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5W

open B5C B5J B5L

/-! ### 0. THE DNF MIRRORS (the filters, the lift, the selection rule, the schema) -/

/-- The DNF pair's value at a point: the head term OR the rest (the cons-form,
B5C.dnfVal_cons — the DNF mirror of B5L.pairCirc_eval_or's head gate OR rest). -/
theorem pairValD_cons (t : List Lit) (rest : List (List Lit)) (p : List Bool) :
    dnfVal (t :: rest) p = (termSat t p || dnfVal rest p) := B5C.dnfVal_cons t rest p

/-- **THE COVER'S ERRS-SET, DNF FORM (FILTERS, computable — the DNF mirror of
B5L.errsPoints):** the enumerated width-`n` points that err the DNF cover, over
B5J's complete finite enumeration (`inputsList` / `mem_inputsList`). -/
def errsPointsD (n : Nat) (cover : List (List Lit)) : List (List Bool) :=
  (inputsList n).filter (fun a => !(dnfVal cover a == satOfBits a))

set_option linter.unusedVariables false in
/-- Errs-set membership, forward (PROVEN). -/
theorem errsPointsD_mem {n : Nat} {cover : List (List Lit)} {p : List Bool}
    (hplen : p.length = n) (herr : dnfVal cover p ≠ satOfBits p) :
    p ∈ errsPointsD n cover :=
  List.mem_filter.mpr ⟨mem_inputsList n p hplen, B5J.bool_bne_true herr⟩

set_option linter.unusedVariables false in
/-- Errs-set membership, backward (PROVEN): a member errs the cover. -/
theorem errsPointsD_errs {n : Nat} {cover : List (List Lit)} {p : List Bool}
    (hplen : p.length = n) (hmem : p ∈ errsPointsD n cover) :
    dnfVal cover p ≠ satOfBits p := by
  rw [errsPointsD, List.mem_filter] at hmem
  exact B5J.bool_bne hmem.2

set_option linter.unusedVariables false in
/-- **THE (F)-PAIRS' ERR-POINTS, DNF FORM (FILTERS, computable — the DNF mirror
of B5L.allPairErrPoints):** over a GIVEN pair sample `pairs`, the enumerated
width-`n` points where EVERY sampled pair errs — the misclassification
candidates. The sample's completeness over the (F)-pairs is an explicit
hypothesis at the lift (`misclassD_of_allErr_member`), never assumed. -/
def allPairErrPointsD (cert : List (List Bool)) (s : Nat)
    (pairs : List (List Lit × List (List Lit))) (n : Nat) : List (List Bool) :=
  (inputsList n).filter (fun p =>
    pairs.all (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p))

set_option linter.unusedVariables false in
/-- Membership in the DNF intersection, in the filter's own terms (PROVEN). -/
theorem mem_allPairErrPointsD (cert : List (List Bool)) (s : Nat)
    (pairs : List (List Lit × List (List Lit))) (n : Nat) (p : List Bool)
    (hplen : p.length = n) :
    p ∈ allPairErrPointsD cert s pairs n ↔
      pairs.all (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p) = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨mem_inputsList n p hplen, h⟩

/-- **THE S0 MISCLASSIFICATION OBLIGATION (the DNF form):** exactly
`B5C.certInvC_extend`'s `hF` load / `B5D.SelC`'s third clause at a fixed point
`p`: every (F)-pair `(t, rest)` errs on `t :: rest` at `p`. -/
def MisclassAtPD (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=
  ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
    B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p

/-- The packaging pin (PROVEN, definitional — B5L.misclassAtP_firstErr_iff's
DNF mirror): the DNF form IS the step's `hF` load. -/
theorem misclassAtPD_iff_hF (cert : List (List Bool)) (s : Nat) (p : List Bool) :
    MisclassAtPD cert s p ↔
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p :=
  Iff.rfl

set_option linter.unusedVariables false in
/-- **THE LIFT — THE BANKED CHAIN'S DNF MIRROR (PROVEN):**
`B5L.misclassP_of_allErr_member`'s mechanism at the toy DNF class: the
intersection membership + the sample's completeness over the (F)-pairs ⟹ the
misclassification obligation `MisclassAtPD` at the entering point. This is the
bridge from the toy-scale computable filters to the obligation the S0 step
(`B5C.certInvC_extend`) consumes. -/
theorem misclassD_of_allErr_member (cert : List (List Bool)) (s n : Nat)
    (pairs : List (List Lit × List (List Lit))) (p : List Bool)
    (hplen : p.length = n)
    (hcomplete : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      B5C.defPairF cert s t rest → (t, rest) ∈ pairs)
    (hmem : p ∈ allPairErrPointsD cert s pairs n) :
    MisclassAtPD cert s p := by
  have hcond := (List.mem_filter.mp hmem).2
  intro t rest hsize hpf heq
  have hin := hcomplete t rest hsize hpf
  have hq := all_extract
    (fun pr => dnfVal (pr.1 :: pr.2) p != satOfBits p) pairs hcond (t, rest) hin
  rw [heq] at hq
  simp at hq

/-- **THE HEADS-RESTRICTED DATUM (the bank's NEW/REPAIR reading's own form):**
every pair whose HEAD is in the emitted class errs at `p` — the recorded
heads pool × the ≤s-term pattern restpool. -/
def MisclassAtPH (cert : List (List Bool)) (s : Nat) (heads : List (List Lit))
    (p : List Bool) : Prop :=
  ∀ (t : List Lit) (rest : List (List Lit)), t ∈ heads → rest.length = s →
    B5C.defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p

/-- **THE HEADS-COMPLETENESS LOAD (HYPOTHESIS-FORM, never a theorem):** every
(F)-pair's head is in the emitted class. At the windows this is the named
load: the emitted class is the rung's RECORDED pool (4 / 6 terms), NOT the
full 3^n pattern census — the FULL reading is the EMPTY counterweight, so
this load is exactly where the consumption's content lives, and it is carried
as a hypothesis, never discharged by trickery. -/
def HeadsComplete (cert : List (List Bool)) (s : Nat) (heads : List (List Lit)) : Prop :=
  ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
    B5C.defPairF cert s t rest → t ∈ heads

/-- **THE WINDOW LIFT (PROVEN — the datum + the heads-completeness ⟹ the FULL
clause):** `misclassD_of_allErr_member`'s mechanism at the product class
(heads × rests): the banked heads-restricted datum + the heads-completeness
assemble the unrestricted misclassification obligation. -/
theorem misclassPD_of_heads_datum (cert : List (List Bool)) (s : Nat)
    (heads : List (List Lit)) (p : List Bool)
    (hdatum : MisclassAtPH cert s heads p) (hcomplete : HeadsComplete cert s heads) :
    MisclassAtPD cert s p :=
  fun t rest hsize hpf => hdatum t rest (hcomplete t rest hsize hpf) hsize hpf

/-- **THE FRESHNESS DERIVATION, DNF FORM (PROVEN):** the cover correct on all
of cert + the point errs the cover ⟹ the point is fresh —
`B5J.errs_not_in_cert`'s DNF mirror. The freshness half is DERIVED, never
assumed. -/
theorem errs_not_in_certD {cert : List (List Bool)} {cover : List (List Lit)}
    {p : List Bool} (hcorrect : B5C.defeats cert cover)
    (herr : dnfVal cover p ≠ satOfBits p) : p ∉ cert :=
  fun hpc => herr (hcorrect p hpc)

/-- **THE INTERSECTION QUESTION, DNF FORM (the named statement —
B5L.IntersectNonempty's mirror):** the (F)-pairs' err-points ∩ the cover's
errs-set is nonempty — the datum the selection-rule form consumes. -/
def IntersectNonemptyD (cert : List (List Bool)) (s n : Nat)
    (cover : List (List Lit)) (pairs : List (List Lit × List (List Lit))) : Prop :=
  ∃ p : List Bool, p ∈ errsPointsD n cover ∧ p ∈ allPairErrPointsD cert s pairs n

/-- **THE SELECTION-RULE FORM AT THE INTERSECTION, DNF (PROVEN —
B5L.constructive_sel_from_intersection's mirror):** the pick riding the
intersection's nonemptiness: given the sample complete over the (F)-pairs and
the intersection nonempty, the loop can pick the RIGHT errs point (any member
errs the cover AND every sampled pair, hence every (F)-pair via the lift) and
the selection closes with the freshness DERIVED. THE HONEST LOAD:
`hcomplete` (the sample's completeness) and `hpick` (the intersection's
nonemptiness) are the two empirical data this route consumes. -/
theorem constructive_sel_from_intersectionD (cert : List (List Bool)) (s n : Nat)
    (cover : List (List Lit)) (pairs : List (List Lit × List (List Lit)))
    (hcorrect : B5C.defeats cert cover)
    (hcomplete : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      B5C.defPairF cert s t rest → (t, rest) ∈ pairs)
    (hpick : IntersectNonemptyD cert s n cover pairs) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ MisclassAtPD cert s p := by
  obtain ⟨p, hmemC, hmemA⟩ := hpick
  have hplen : p.length = n := inputsList_uniform n p (List.mem_filter.mp hmemC).1
  have herr := errsPointsD_errs hplen hmemC
  exact ⟨p, errs_not_in_certD hcorrect herr, hplen,
    misclassD_of_allErr_member cert s n pairs p hplen hcomplete hmemA⟩

/-- **THE ROUTE B DATUM, DNF FORM (the emitted window's datum, packaged):** the
entering point's length, the cert's uniformity, and the misclassification at
the pick. -/
def RouteBDatumD (cert : List (List Bool)) (s n : Nat) (p : List Bool) : Prop :=
  p.length = n ∧ (∀ a ∈ cert, a.length = n) ∧ MisclassAtPD cert s p

/-- **routeB_window_step_DNF — THE S0 ROUTE B'S CLOSURE AT A WINDOW (PROVEN,
the schema — B5Q.routeB_window_step's DNF mirror):** the S0 certificate at
rung s + the entering point + the datum ⟹ the extended certificate
`cert ++ [p]` carries the S0 invariant at rung s + 1. The chain: the
intersection's nonemptiness → the pick (freshness DERIVED via
`errs_not_in_certD`) → the step (`B5C.certInvC_extend`). -/
theorem routeB_window_step_DNF (cert : List (List Bool)) (s n : Nat) (p : List Bool)
    (hcert : B5C.CertInvC s n cert) (hp : p ∉ cert) (hdatum : RouteBDatumD cert s n p) :
    B5C.CertInvC (s + 1) n (cert ++ [p]) :=
  B5C.certInvC_extend cert s n p hcert hp hdatum.1 hdatum.2.2

/-- The step in `Closure.TrackInvC`'s own terms (the window's schema form). -/
theorem trackInvC_step_window_DNF (cert : List (List Bool)) (s n : Nat) (p : List Bool)
    (hcert : B5C.CertInvC s n cert) (hp : p ∉ cert) (hdatum : RouteBDatumD cert s n p) :
    Closure.TrackInvC (s + 1) :=
  ⟨n, cert ++ [p], routeB_window_step_DNF cert s n p hcert hp hdatum⟩

/-! ### 1. THE FINITE-CLASS FORM (the emitted census classes at the viable windows) -/

/-- **THE WINDOW n = 8, s = 2 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 4 terms; the FULL
census would be 3^8 single patterns). -/
def heads8_2 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 8, s = 2:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS8_2 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 8, s = 2:** the run's A minus its
last point (4 points, MSB-first). -/
def cert8_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false]]

/-- **THE PICK AT n = 8, s = 2:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx8_2 : Nat := 192
def p8_2 : List Bool := bitsOf 8 pIdx8_2

/-- **THE INTERSECTION'S POINTS AT n = 8, s = 2 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 32 (banked as `bankCount8_2`); the emitted
point list is the bank's own listing (32 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx8_2 : List Nat :=
    [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
    208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]
def bankCount8_2 : Nat := 32

/-- **THE WINDOW n = 8, s = 3 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 6 terms; the FULL
census would be 3^8 single patterns). -/
def heads8_3 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 8, s = 3:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS8_3 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 8, s = 3:** the run's A minus its
last point (6 points, MSB-first). -/
def cert8_3 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false],
    [true, false, true, false, false, true, false, false],
    [false, false, false, false, false, true, false, false]]

/-- **THE PICK AT n = 8, s = 3:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx8_3 : Nat := 196
def p8_3 : List Bool := bitsOf 8 pIdx8_3

/-- **THE INTERSECTION'S POINTS AT n = 8, s = 3 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 16 (banked as `bankCount8_3`); the emitted
point list is the bank's own listing (16 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx8_3 : List Nat :=
    [196, 197, 198, 199, 204, 205, 206, 207, 212, 213, 214, 215, 220, 221, 222, 223]
def bankCount8_3 : Nat := 16

/-- **THE WINDOW n = 10, s = 2 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 4 terms; the FULL
census would be 3^10 single patterns). -/
def heads10_2 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 10, s = 2:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS10_2 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 10, s = 2:** the run's A minus its
last point (4 points, MSB-first). -/
def cert10_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false]]

/-- **THE PICK AT n = 10, s = 2:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx10_2 : Nat := 768
def p10_2 : List Bool := bitsOf 10 pIdx10_2

/-- **THE INTERSECTION'S POINTS AT n = 10, s = 2 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 116 (banked as `bankCount10_2`); the emitted
point list is the bank's own listing (64 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx10_2 : List Nat :=
    [768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783,
    784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799,
    800, 801, 802, 803, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 825,
    826, 827, 828, 829, 830, 831, 832, 833, 836, 837, 838, 839, 840, 841, 842, 843]
def bankCount10_2 : Nat := 116

/-- **THE WINDOW n = 10, s = 3 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 6 terms; the FULL
census would be 3^10 single patterns). -/
def heads10_3 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 10, s = 3:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS10_3 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 10, s = 3:** the run's A minus its
last point (6 points, MSB-first). -/
def cert10_3 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false],
    [true, false, true, false, false, true, false, false, false, false],
    [false, false, false, false, false, true, false, false, false, false]]

/-- **THE PICK AT n = 10, s = 3:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx10_3 : Nat := 784
def p10_3 : List Bool := bitsOf 10 pIdx10_3

/-- **THE INTERSECTION'S POINTS AT n = 10, s = 3 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 59 (banked as `bankCount10_3`); the emitted
point list is the bank's own listing (59 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx10_3 : List Nat :=
    [784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799,
    816, 817, 818, 819, 825, 826, 827, 828, 829, 830, 831, 848, 849, 850, 851, 852,
    853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863, 880, 881, 882, 883, 884,
    885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]
def bankCount10_3 : Nat := 59

/-- **THE WINDOW n = 12, s = 2 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 4 terms; the FULL
census would be 3^12 single patterns). -/
def heads12_2 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 12, s = 2:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS12_2 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 12, s = 2:** the run's A minus its
last point (4 points, MSB-first). -/
def cert12_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false, false]]

/-- **THE PICK AT n = 12, s = 2:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx12_2 : Nat := 3072
def p12_2 : List Bool := bitsOf 12 pIdx12_2

/-- **THE INTERSECTION'S POINTS AT n = 12, s = 2 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 450 (banked as `bankCount12_2`); the emitted
point list is the bank's own listing (64 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx12_2 : List Nat :=
    [3072, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086, 3087,
    3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103,
    3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119,
    3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135]
def bankCount12_2 : Nat := 450

/-- **THE WINDOW n = 12, s = 3 — THE RECORDED HEADS POOL (the census class,
emitted as Lean data):** the rung's recorded cover terms (deduped — at the
viable rungs the recorded new_terms pool = the recorded repair_terms pool =
the rung's cover terms, generator-checked; 6 terms; the FULL
census would be 3^12 single patterns). -/
def heads12_3 : List (List Lit) :=
    [[Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE FINAL-STEP COVER AT n = 12, s = 3:** the last cover event's own
terms — the loop's actual predictor at resolution, correct on the whole
entering cert (generator-checked against satOfBits; the freshness carrier).
THE HONEST NOTE: the RUNG-UNION reading (the OR over ALL recorded events'
terms) has the SAME NEW/REPAIR intersection verdicts (generator-checked
point-for-point) but errs cert points, so it cannot carry freshness — the
FINAL-STEP reading is the discharge's cover. -/
def coverFS12_3 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]

/-- **THE ENTERING CERTIFICATE AT n = 12, s = 3:** the run's A minus its
last point (6 points, MSB-first). -/
def cert12_3 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, true, false, false, false, false, false, false],
    [false, false, false, false, false, true, false, false, false, false, false, false]]

/-- **THE PICK AT n = 12, s = 3:** the intersection's FIRST point (the
selection-rule form's freedom: the loop may pick ANY errs point carrying the
misclassification; the bank's computed firstErr is DODGED at every sampled
rung — `firstErr_dodged_all` below — so the pick rides the intersection,
never the computed first). -/
def pIdx12_3 : Nat := 3136
def p12_3 : List Bool := bitsOf 12 pIdx12_3

/-- **THE INTERSECTION'S POINTS AT n = 12, s = 3 (THE BANKED DATUM AS
LITERALS):** the NEW/REPAIR intersection (the same list under the FINAL-STEP
and RUNG-UNION readings, generator-checked) as the enumeration's MSB-first
indices — the intersection's nonemptiness banked as explicit Lean data.
THE BANK'S FULL COUNT IS 234 (banked as `bankCount12_3`); the emitted
point list is the bank's own listing (64 points — the bank's
64-point truncation where the full count is larger; its truncation flag is
set in the bank) — still a NONEMPTY nonemptiness datum, and the pick's home.
-/
def interIdx12_3 : List Nat :=
    [3136, 3137, 3138, 3139, 3140, 3141, 3142, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150, 3151,
    3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165, 3166, 3167,
    3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3179, 3180, 3181, 3182, 3183,
    3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199]
def bankCount12_3 : Nat := 234

/-! ### 2. THE KERNEL CHECKS (all by `decide` over Statement.lean's own definitions) -/

/-! #### The window n = 8, s = 2 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (4). -/
theorem heads8_2_fullwidth :
    (heads8_2.all (fun t => t.length == 8)) = true := by decide

theorem heads8_2_count : heads8_2.length = 4 := by decide

/-- The entering cert is UNIFORM (every point width 8) and its count is the
bank's (4); its points are DISTINCT (each appears exactly once). -/
theorem cert8_2_uniform :
    (cert8_2.all (fun a => a.length == 8)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert8_2, a.length = 8` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert8_2_uniform_mem : ∀ a ∈ cert8_2, a.length = 8 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 8) cert8_2
    cert8_2_uniform a ha)

theorem cert8_2_count : cert8_2.length = 4 := by decide

theorem cert8_2_distinct :
    (cert8_2.all (fun a => (cert8_2.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS8_2_correct :
    (cert8_2.all (fun a => dnfVal coverFS8_2 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p8_2 ∉ cert8_2` — never a hypothesis). -/
theorem pick8_2_len : p8_2.length = 8 := bitsOf_length 8 pIdx8_2

theorem pick8_2_fresh : p8_2 ∉ cert8_2 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick8_2_errs : dnfVal coverFS8_2 p8_2 ≠ satOfBits p8_2 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter8_2_mem : p8_2 ∈ (interIdx8_2.map (bitsOf 8)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter8_2_errs :
    ((interIdx8_2.map (bitsOf 8)).all (fun a => !(dnfVal coverFS8_2 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter8_2_fresh :
    ((interIdx8_2.map (bitsOf 8)).all (fun a => !(cert8_2.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 32 (≥ 1 — the nonemptiness datum), the
emitted listing is a 32-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter8_2_banked :
    bankCount8_2 ≥ 1 ∧ interIdx8_2.length ≤ bankCount8_2 ∧
    0 < interIdx8_2.length :=
    by decide

/-- The emitted listing's length (32). -/
theorem inter8_2_listed : interIdx8_2.length = 32 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick8_2_first : pIdx8_2 = interIdx8_2.headD 0 := by decide

/-! #### The window n = 8, s = 3 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (6). -/
theorem heads8_3_fullwidth :
    (heads8_3.all (fun t => t.length == 8)) = true := by decide

theorem heads8_3_count : heads8_3.length = 6 := by decide

/-- The entering cert is UNIFORM (every point width 8) and its count is the
bank's (6); its points are DISTINCT (each appears exactly once). -/
theorem cert8_3_uniform :
    (cert8_3.all (fun a => a.length == 8)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert8_3, a.length = 8` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert8_3_uniform_mem : ∀ a ∈ cert8_3, a.length = 8 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 8) cert8_3
    cert8_3_uniform a ha)

theorem cert8_3_count : cert8_3.length = 6 := by decide

theorem cert8_3_distinct :
    (cert8_3.all (fun a => (cert8_3.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS8_3_correct :
    (cert8_3.all (fun a => dnfVal coverFS8_3 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p8_3 ∉ cert8_3` — never a hypothesis). -/
theorem pick8_3_len : p8_3.length = 8 := bitsOf_length 8 pIdx8_3

theorem pick8_3_fresh : p8_3 ∉ cert8_3 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick8_3_errs : dnfVal coverFS8_3 p8_3 ≠ satOfBits p8_3 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter8_3_mem : p8_3 ∈ (interIdx8_3.map (bitsOf 8)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter8_3_errs :
    ((interIdx8_3.map (bitsOf 8)).all (fun a => !(dnfVal coverFS8_3 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter8_3_fresh :
    ((interIdx8_3.map (bitsOf 8)).all (fun a => !(cert8_3.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 16 (≥ 1 — the nonemptiness datum), the
emitted listing is a 16-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter8_3_banked :
    bankCount8_3 ≥ 1 ∧ interIdx8_3.length ≤ bankCount8_3 ∧
    0 < interIdx8_3.length :=
    by decide

/-- The emitted listing's length (16). -/
theorem inter8_3_listed : interIdx8_3.length = 16 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick8_3_first : pIdx8_3 = interIdx8_3.headD 0 := by decide

/-! #### The window n = 10, s = 2 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (4). -/
theorem heads10_2_fullwidth :
    (heads10_2.all (fun t => t.length == 10)) = true := by decide

theorem heads10_2_count : heads10_2.length = 4 := by decide

/-- The entering cert is UNIFORM (every point width 10) and its count is the
bank's (4); its points are DISTINCT (each appears exactly once). -/
theorem cert10_2_uniform :
    (cert10_2.all (fun a => a.length == 10)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert10_2, a.length = 10` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert10_2_uniform_mem : ∀ a ∈ cert10_2, a.length = 10 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 10) cert10_2
    cert10_2_uniform a ha)

theorem cert10_2_count : cert10_2.length = 4 := by decide

theorem cert10_2_distinct :
    (cert10_2.all (fun a => (cert10_2.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS10_2_correct :
    (cert10_2.all (fun a => dnfVal coverFS10_2 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p10_2 ∉ cert10_2` — never a hypothesis). -/
theorem pick10_2_len : p10_2.length = 10 := bitsOf_length 10 pIdx10_2

theorem pick10_2_fresh : p10_2 ∉ cert10_2 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick10_2_errs : dnfVal coverFS10_2 p10_2 ≠ satOfBits p10_2 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter10_2_mem : p10_2 ∈ (interIdx10_2.map (bitsOf 10)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter10_2_errs :
    ((interIdx10_2.map (bitsOf 10)).all (fun a => !(dnfVal coverFS10_2 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter10_2_fresh :
    ((interIdx10_2.map (bitsOf 10)).all (fun a => !(cert10_2.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 116 (≥ 1 — the nonemptiness datum), the
emitted listing is a 64-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter10_2_banked :
    bankCount10_2 ≥ 1 ∧ interIdx10_2.length ≤ bankCount10_2 ∧
    0 < interIdx10_2.length :=
    by decide

/-- The emitted listing's length (64). -/
theorem inter10_2_listed : interIdx10_2.length = 64 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick10_2_first : pIdx10_2 = interIdx10_2.headD 0 := by decide

/-! #### The window n = 10, s = 3 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (6). -/
theorem heads10_3_fullwidth :
    (heads10_3.all (fun t => t.length == 10)) = true := by decide

theorem heads10_3_count : heads10_3.length = 6 := by decide

/-- The entering cert is UNIFORM (every point width 10) and its count is the
bank's (6); its points are DISTINCT (each appears exactly once). -/
theorem cert10_3_uniform :
    (cert10_3.all (fun a => a.length == 10)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert10_3, a.length = 10` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert10_3_uniform_mem : ∀ a ∈ cert10_3, a.length = 10 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 10) cert10_3
    cert10_3_uniform a ha)

theorem cert10_3_count : cert10_3.length = 6 := by decide

theorem cert10_3_distinct :
    (cert10_3.all (fun a => (cert10_3.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS10_3_correct :
    (cert10_3.all (fun a => dnfVal coverFS10_3 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p10_3 ∉ cert10_3` — never a hypothesis). -/
theorem pick10_3_len : p10_3.length = 10 := bitsOf_length 10 pIdx10_3

theorem pick10_3_fresh : p10_3 ∉ cert10_3 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick10_3_errs : dnfVal coverFS10_3 p10_3 ≠ satOfBits p10_3 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter10_3_mem : p10_3 ∈ (interIdx10_3.map (bitsOf 10)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter10_3_errs :
    ((interIdx10_3.map (bitsOf 10)).all (fun a => !(dnfVal coverFS10_3 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter10_3_fresh :
    ((interIdx10_3.map (bitsOf 10)).all (fun a => !(cert10_3.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 59 (≥ 1 — the nonemptiness datum), the
emitted listing is a 59-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter10_3_banked :
    bankCount10_3 ≥ 1 ∧ interIdx10_3.length ≤ bankCount10_3 ∧
    0 < interIdx10_3.length :=
    by decide

/-- The emitted listing's length (59). -/
theorem inter10_3_listed : interIdx10_3.length = 59 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick10_3_first : pIdx10_3 = interIdx10_3.headD 0 := by decide

/-! #### The window n = 12, s = 2 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (4). -/
theorem heads12_2_fullwidth :
    (heads12_2.all (fun t => t.length == 12)) = true := by decide

theorem heads12_2_count : heads12_2.length = 4 := by decide

/-- The entering cert is UNIFORM (every point width 12) and its count is the
bank's (4); its points are DISTINCT (each appears exactly once). -/
theorem cert12_2_uniform :
    (cert12_2.all (fun a => a.length == 12)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert12_2, a.length = 12` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert12_2_uniform_mem : ∀ a ∈ cert12_2, a.length = 12 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 12) cert12_2
    cert12_2_uniform a ha)

theorem cert12_2_count : cert12_2.length = 4 := by decide

theorem cert12_2_distinct :
    (cert12_2.all (fun a => (cert12_2.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS12_2_correct :
    (cert12_2.all (fun a => dnfVal coverFS12_2 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p12_2 ∉ cert12_2` — never a hypothesis). -/
theorem pick12_2_len : p12_2.length = 12 := bitsOf_length 12 pIdx12_2

theorem pick12_2_fresh : p12_2 ∉ cert12_2 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick12_2_errs : dnfVal coverFS12_2 p12_2 ≠ satOfBits p12_2 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter12_2_mem : p12_2 ∈ (interIdx12_2.map (bitsOf 12)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter12_2_errs :
    ((interIdx12_2.map (bitsOf 12)).all (fun a => !(dnfVal coverFS12_2 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter12_2_fresh :
    ((interIdx12_2.map (bitsOf 12)).all (fun a => !(cert12_2.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 450 (≥ 1 — the nonemptiness datum), the
emitted listing is a 64-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter12_2_banked :
    bankCount12_2 ≥ 1 ∧ interIdx12_2.length ≤ bankCount12_2 ∧
    0 < interIdx12_2.length :=
    by decide

/-- The emitted listing's length (64). -/
theorem inter12_2_listed : interIdx12_2.length = 64 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick12_2_first : pIdx12_2 = interIdx12_2.headD 0 := by decide

/-! #### The window n = 12, s = 3 -/

/-- The heads are FULL-WIDTH (the pattern form's defining property) and the
pool has the bank's deduped count (6). -/
theorem heads12_3_fullwidth :
    (heads12_3.all (fun t => t.length == 12)) = true := by decide

theorem heads12_3_count : heads12_3.length = 6 := by decide

/-- The entering cert is UNIFORM (every point width 12) and its count is the
bank's (6); its points are DISTINCT (each appears exactly once). -/
theorem cert12_3_uniform :
    (cert12_3.all (fun a => a.length == 12)) = true := by decide

set_option linter.unusedVariables false in
/-- The uniformity clause in `∀ a ∈ cert12_3, a.length = 12` form (the
bridge the datum consumes — `all_extract`'s reader). -/
theorem cert12_3_uniform_mem : ∀ a ∈ cert12_3, a.length = 12 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 12) cert12_3
    cert12_3_uniform a ha)

theorem cert12_3_count : cert12_3.length = 6 := by decide

theorem cert12_3_distinct :
    (cert12_3.all (fun a => (cert12_3.filter (fun b => b == a)).length == 1)) = true :=
    by decide

/-- **THE COVER'S CORRECTNESS ON THE ENTERING CERT (PROVEN, kernel-checked):**
the FINAL-STEP cover predicts every entering-cert point correctly — the
freshness carrier's datum. -/
theorem coverFS12_3_correct :
    (cert12_3.all (fun a => dnfVal coverFS12_3 a == satOfBits a)) = true :=
    by decide

/-- The pick's length (by construction) and FRESHNESS (PROVEN, kernel-checked:
`p12_3 ∉ cert12_3` — never a hypothesis). -/
theorem pick12_3_len : p12_3.length = 12 := bitsOf_length 12 pIdx12_3

theorem pick12_3_fresh : p12_3 ∉ cert12_3 := by decide

/-- **THE PICK ERRS THE COVER (PROVEN, kernel-checked):** the pick is an errs
point of the FINAL-STEP cover. -/
theorem pick12_3_errs : dnfVal coverFS12_3 p12_3 ≠ satOfBits p12_3 := by decide

/-- **THE PICK IS IN THE INTERSECTION (PROVEN, kernel-checked):** the banked
datum's membership half — the pick is one of the emitted intersection points.
-/
theorem inter12_3_mem : p12_3 ∈ (interIdx12_3.map (bitsOf 12)) := by decide

/-- **THE WHOLE EMITTED INTERSECTION ERRS THE COVER (PROVEN, kernel-checked):**
every emitted intersection point is a cover errs point — the err-set half of
the banked datum, checked pointwise over the emitted literals. -/
theorem inter12_3_errs :
    ((interIdx12_3.map (bitsOf 12)).all (fun a => !(dnfVal coverFS12_3 a == satOfBits a))) = true :=
    by decide

/-- **THE WHOLE EMITTED INTERSECTION IS FRESH (PROVEN, kernel-checked):** no
emitted intersection point is an entering-cert point. -/
theorem inter12_3_fresh :
    ((interIdx12_3.map (bitsOf 12)).all (fun a => !(cert12_3.any (fun b => b == a)))) = true :=
    by decide

/-- **THE INTERSECTION'S BANKED COUNT AND ITS LISTING (PROVEN, kernel-checked):**
the bank's FULL count is 234 (≥ 1 — the nonemptiness datum), the
emitted listing is a 64-point sublist-scale of it, and the
listing is NONEMPTY (the pick's home). -/
theorem inter12_3_banked :
    bankCount12_3 ≥ 1 ∧ interIdx12_3.length ≤ bankCount12_3 ∧
    0 < interIdx12_3.length :=
    by decide

/-- The emitted listing's length (64). -/
theorem inter12_3_listed : interIdx12_3.length = 64 := by decide

/-- The pick's provenance: it IS the intersection's first point. -/
theorem pick12_3_first : pIdx12_3 = interIdx12_3.headD 0 := by decide

/-! ### 3. THE PER-WINDOW S0 ROUTE B CLOSURES (the schema form) -/

/-! #### The window n = 8, s = 2: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 8, s = 2 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤2-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 32, banked as `bankCount8_2`; the emitted listing
`interIdx8_2` — 32 points, kernel-checked: the pick's
membership `inter8_2_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum8_2 : Prop := MisclassAtPH cert8_2 2 heads8_2 p8_2

/-- **THE HEADS-COMPLETENESS LOAD AT n = 8, s = 2 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^8 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete8_2 : Prop := HeadsComplete cert8_2 2 heads8_2

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum8_2 (hdatum : DnfDatum8_2) (hcomplete : HeadsComplete8_2) :
    MisclassAtPD cert8_2 2 p8_2 :=
  misclassPD_of_heads_datum cert8_2 2 heads8_2 p8_2 hdatum hcomplete

/-- **routeB_win8_2 — THE S0 ROUTE B RECEIPT AT n = 8, s = 2 (the schema):**
the entering cert's rung-2 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert8_2 ++ [p8_2]` carries the
S0 invariant at rung 3. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick8_2_fresh` / `pick8_2_len` / `cert8_2_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win8_2 (hcert : B5C.CertInvC 2 8 cert8_2)
    (hdatum : DnfDatum8_2) (hcomplete : HeadsComplete8_2) :
    B5C.CertInvC 3 8 (cert8_2 ++ [p8_2]) :=
  routeB_window_step_DNF cert8_2 2 8 p8_2 hcert pick8_2_fresh
    ⟨pick8_2_len, cert8_2_uniform_mem, hF_of_datum8_2 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 2 → 3
step closed at the window. -/
theorem trackInvC_win8_2 (hcert : B5C.CertInvC 2 8 cert8_2)
    (hdatum : DnfDatum8_2) (hcomplete : HeadsComplete8_2) :
    Closure.TrackInvC 3 :=
  ⟨8, cert8_2 ++ [p8_2], routeB_win8_2 hcert hdatum hcomplete⟩

/-! #### The window n = 8, s = 3: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 8, s = 3 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤3-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 16, banked as `bankCount8_3`; the emitted listing
`interIdx8_3` — 16 points, kernel-checked: the pick's
membership `inter8_3_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum8_3 : Prop := MisclassAtPH cert8_3 3 heads8_3 p8_3

/-- **THE HEADS-COMPLETENESS LOAD AT n = 8, s = 3 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^8 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete8_3 : Prop := HeadsComplete cert8_3 3 heads8_3

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum8_3 (hdatum : DnfDatum8_3) (hcomplete : HeadsComplete8_3) :
    MisclassAtPD cert8_3 3 p8_3 :=
  misclassPD_of_heads_datum cert8_3 3 heads8_3 p8_3 hdatum hcomplete

/-- **routeB_win8_3 — THE S0 ROUTE B RECEIPT AT n = 8, s = 3 (the schema):**
the entering cert's rung-3 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert8_3 ++ [p8_3]` carries the
S0 invariant at rung 4. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick8_3_fresh` / `pick8_3_len` / `cert8_3_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win8_3 (hcert : B5C.CertInvC 3 8 cert8_3)
    (hdatum : DnfDatum8_3) (hcomplete : HeadsComplete8_3) :
    B5C.CertInvC 4 8 (cert8_3 ++ [p8_3]) :=
  routeB_window_step_DNF cert8_3 3 8 p8_3 hcert pick8_3_fresh
    ⟨pick8_3_len, cert8_3_uniform_mem, hF_of_datum8_3 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 3 → 4
step closed at the window. -/
theorem trackInvC_win8_3 (hcert : B5C.CertInvC 3 8 cert8_3)
    (hdatum : DnfDatum8_3) (hcomplete : HeadsComplete8_3) :
    Closure.TrackInvC 4 :=
  ⟨8, cert8_3 ++ [p8_3], routeB_win8_3 hcert hdatum hcomplete⟩

/-! #### The window n = 10, s = 2: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 10, s = 2 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤2-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 116, banked as `bankCount10_2`; the emitted listing
`interIdx10_2` — 64 points, kernel-checked: the pick's
membership `inter10_2_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum10_2 : Prop := MisclassAtPH cert10_2 2 heads10_2 p10_2

/-- **THE HEADS-COMPLETENESS LOAD AT n = 10, s = 2 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^10 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete10_2 : Prop := HeadsComplete cert10_2 2 heads10_2

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum10_2 (hdatum : DnfDatum10_2) (hcomplete : HeadsComplete10_2) :
    MisclassAtPD cert10_2 2 p10_2 :=
  misclassPD_of_heads_datum cert10_2 2 heads10_2 p10_2 hdatum hcomplete

/-- **routeB_win10_2 — THE S0 ROUTE B RECEIPT AT n = 10, s = 2 (the schema):**
the entering cert's rung-2 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert10_2 ++ [p10_2]` carries the
S0 invariant at rung 3. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick10_2_fresh` / `pick10_2_len` / `cert10_2_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win10_2 (hcert : B5C.CertInvC 2 10 cert10_2)
    (hdatum : DnfDatum10_2) (hcomplete : HeadsComplete10_2) :
    B5C.CertInvC 3 10 (cert10_2 ++ [p10_2]) :=
  routeB_window_step_DNF cert10_2 2 10 p10_2 hcert pick10_2_fresh
    ⟨pick10_2_len, cert10_2_uniform_mem, hF_of_datum10_2 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 2 → 3
step closed at the window. -/
theorem trackInvC_win10_2 (hcert : B5C.CertInvC 2 10 cert10_2)
    (hdatum : DnfDatum10_2) (hcomplete : HeadsComplete10_2) :
    Closure.TrackInvC 3 :=
  ⟨10, cert10_2 ++ [p10_2], routeB_win10_2 hcert hdatum hcomplete⟩

/-! #### The window n = 10, s = 3: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 10, s = 3 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤3-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 59, banked as `bankCount10_3`; the emitted listing
`interIdx10_3` — 59 points, kernel-checked: the pick's
membership `inter10_3_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum10_3 : Prop := MisclassAtPH cert10_3 3 heads10_3 p10_3

/-- **THE HEADS-COMPLETENESS LOAD AT n = 10, s = 3 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^10 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete10_3 : Prop := HeadsComplete cert10_3 3 heads10_3

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum10_3 (hdatum : DnfDatum10_3) (hcomplete : HeadsComplete10_3) :
    MisclassAtPD cert10_3 3 p10_3 :=
  misclassPD_of_heads_datum cert10_3 3 heads10_3 p10_3 hdatum hcomplete

/-- **routeB_win10_3 — THE S0 ROUTE B RECEIPT AT n = 10, s = 3 (the schema):**
the entering cert's rung-3 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert10_3 ++ [p10_3]` carries the
S0 invariant at rung 4. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick10_3_fresh` / `pick10_3_len` / `cert10_3_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win10_3 (hcert : B5C.CertInvC 3 10 cert10_3)
    (hdatum : DnfDatum10_3) (hcomplete : HeadsComplete10_3) :
    B5C.CertInvC 4 10 (cert10_3 ++ [p10_3]) :=
  routeB_window_step_DNF cert10_3 3 10 p10_3 hcert pick10_3_fresh
    ⟨pick10_3_len, cert10_3_uniform_mem, hF_of_datum10_3 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 3 → 4
step closed at the window. -/
theorem trackInvC_win10_3 (hcert : B5C.CertInvC 3 10 cert10_3)
    (hdatum : DnfDatum10_3) (hcomplete : HeadsComplete10_3) :
    Closure.TrackInvC 4 :=
  ⟨10, cert10_3 ++ [p10_3], routeB_win10_3 hcert hdatum hcomplete⟩

/-! #### The window n = 12, s = 2: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 12, s = 2 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤2-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 450, banked as `bankCount12_2`; the emitted listing
`interIdx12_2` — 64 points, kernel-checked: the pick's
membership `inter12_2_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum12_2 : Prop := MisclassAtPH cert12_2 2 heads12_2 p12_2

/-- **THE HEADS-COMPLETENESS LOAD AT n = 12, s = 2 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^12 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete12_2 : Prop := HeadsComplete cert12_2 2 heads12_2

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum12_2 (hdatum : DnfDatum12_2) (hcomplete : HeadsComplete12_2) :
    MisclassAtPD cert12_2 2 p12_2 :=
  misclassPD_of_heads_datum cert12_2 2 heads12_2 p12_2 hdatum hcomplete

/-- **routeB_win12_2 — THE S0 ROUTE B RECEIPT AT n = 12, s = 2 (the schema):**
the entering cert's rung-2 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert12_2 ++ [p12_2]` carries the
S0 invariant at rung 3. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick12_2_fresh` / `pick12_2_len` / `cert12_2_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win12_2 (hcert : B5C.CertInvC 2 12 cert12_2)
    (hdatum : DnfDatum12_2) (hcomplete : HeadsComplete12_2) :
    B5C.CertInvC 3 12 (cert12_2 ++ [p12_2]) :=
  routeB_window_step_DNF cert12_2 2 12 p12_2 hcert pick12_2_fresh
    ⟨pick12_2_len, cert12_2_uniform_mem, hF_of_datum12_2 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 2 → 3
step closed at the window. -/
theorem trackInvC_win12_2 (hcert : B5C.CertInvC 2 12 cert12_2)
    (hdatum : DnfDatum12_2) (hcomplete : HeadsComplete12_2) :
    Closure.TrackInvC 3 :=
  ⟨12, cert12_2 ++ [p12_2], routeB_win12_2 hcert hdatum hcomplete⟩

/-! #### The window n = 12, s = 3: the discharge -/

/-- **THE BANKED NEW/REPAIR DATUM AT n = 12, s = 3 (HYPOTHESIS-FORM — the
bank's exact enumeration, never a Lean theorem here):** the NEW/REPAIR
intersection of the (F)-pairs' err-points (the recorded heads pool × the
≤3-term pattern restpool) with the cover's errs-set is NONEMPTY (the bank's
FULL count 234, banked as `bankCount12_3`; the emitted listing
`interIdx12_3` — 64 points, kernel-checked: the pick's
membership `inter12_3_mem`, the whole listing's errs + freshness), and
EVERY point of it errs EVERY (F)-pair — at the pick, exactly this form. The
FULL reading is the EMPTY counterweight (`full_empty_all`); the dodge-free
corner is the singleton ON certificate cert = {p}; the loop's computed
firstErr is dodged here (as at every sampled rung), so the pick rides the
intersection. -/
def DnfDatum12_3 : Prop := MisclassAtPH cert12_3 3 heads12_3 p12_3

/-- **THE HEADS-COMPLETENESS LOAD AT n = 12, s = 3 (HYPOTHESIS-FORM — the
named load):** every (F)-pair's head is recorded — the load whose content is
the consumption itself (the emitted pool is the rung's RECORDED terms, not
the 3^12 census; the FULL reading is empty, so this load is never
discharged by trickery). -/
def HeadsComplete12_3 : Prop := HeadsComplete cert12_3 3 heads12_3

/-- **THE WINDOW'S hF (PROVEN, conditional on the two named loads):** the FULL
misclassification clause `B5C.certInvC_extend` consumes, assembled from the
banked datum + the heads-completeness via the window lift
(`misclassPD_of_heads_datum` — `misclassD_of_allErr_member`'s mechanism). -/
theorem hF_of_datum12_3 (hdatum : DnfDatum12_3) (hcomplete : HeadsComplete12_3) :
    MisclassAtPD cert12_3 3 p12_3 :=
  misclassPD_of_heads_datum cert12_3 3 heads12_3 p12_3 hdatum hcomplete

/-- **routeB_win12_3 — THE S0 ROUTE B RECEIPT AT n = 12, s = 3 (the schema):**
the entering cert's rung-3 invariant (the receipts' antecedent,
hypothesis-form: the rung the entering cert's resistance supports) + the two
named loads ⟹ the extended certificate `cert12_3 ++ [p12_3]` carries the
S0 invariant at rung 4. The FRESHNESS and LENGTH halves are PROVEN
kernel-checked (`pick12_3_fresh` / `pick12_3_len` / `cert12_3_uniform_mem`),
never hypotheses; the misclassification half rides the two named loads. -/
theorem routeB_win12_3 (hcert : B5C.CertInvC 3 12 cert12_3)
    (hdatum : DnfDatum12_3) (hcomplete : HeadsComplete12_3) :
    B5C.CertInvC 4 12 (cert12_3 ++ [p12_3]) :=
  routeB_window_step_DNF cert12_3 3 12 p12_3 hcert pick12_3_fresh
    ⟨pick12_3_len, cert12_3_uniform_mem, hF_of_datum12_3 hdatum hcomplete⟩

/-- The step in `Closure.TrackInvC`'s own terms — the S0 loop's rung 3 → 4
step closed at the window. -/
theorem trackInvC_win12_3 (hcert : B5C.CertInvC 3 12 cert12_3)
    (hdatum : DnfDatum12_3) (hcomplete : HeadsComplete12_3) :
    Closure.TrackInvC 4 :=
  ⟨12, cert12_3 ++ [p12_3], routeB_win12_3 hcert hdatum hcomplete⟩

/-! ### 4. THE HONEST SCOPE (the schema form, the counterweight, the dodge structure) -/

/-- **THE DEMONSTRATED WINDOWS' LEDGER (the schema's demonstrated form):** the
six NEW/REPAIR-viable sampled windows at s ≤ 3 — a LEDGER, not a claim: the
per-window discharges live in the receipts above; the schema names the
demonstrated windows and nothing more. -/
def DnfWindows : List (Nat × Nat) := [(8, 2), (8, 3), (10, 2), (10, 3), (12, 2), (12, 3)]

theorem schemaD_receipts :
    DnfWindows.length = 6 ∧
    DnfWindows = [(8, 2), (8, 3), (10, 2), (10, 3), (12, 2), (12, 3)] ∧
    (8, 2) ∈ DnfWindows ∧
    (8, 3) ∈ DnfWindows ∧
    (10, 2) ∈ DnfWindows ∧
    (10, 3) ∈ DnfWindows ∧
    (12, 2) ∈ DnfWindows ∧
    (12, 3) ∈ DnfWindows :=
  by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **THE DEMONSTRATED/UNIFORM DISTINCTION, PINNED (PROVEN —
B5S.schema_not_uniform's discipline):** the demonstrated ledger is PROPER —
windows exist that carry NO banked discharge in this ledger — so the schema
is the demonstrated form, not the uniform claim. The uniform claim (a banked
discharge at every window) is NOT stated anywhere in this file. -/
theorem schemaD_not_uniform : ∃ w : Nat × Nat, w ∉ DnfWindows :=
  ⟨(7, 7), by decide⟩

/-- **THE BANKED RUNG LEDGER:** the sample's 11 recorded-cover rungs, in the
banks' order. -/
def RungLedger : List (Nat × Nat) := [(8, 2), (8, 3), (8, 4), (10, 2), (10, 3), (10, 4), (12, 2), (12, 3), (12, 4), (12, 9), (12, 10)]

/-- **THE FULL READING'S VERDICT PER RUNG (the bank's FULL-variant intersection
counts, in the ledger's order):** EMPTY everywhere — the honest counterweight.
-/
def FullCounts : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **THE HONEST COUNTERWEIGHT (PROVEN, the banked negative):** the FULL
reading — ALL 3^n single patterns as heads over the whole ≤s-term pattern
restpool — has an EMPTY intersection at EVERY sampled rung; the S2 negative
generalizes to S0, and the gap is SELECTION-MECHANISM-SHAPED (the dodgers are
named below). The Route B discharge above is the NEW/REPAIR reading ONLY —
never the FULL reading. -/
theorem full_empty_all :
    (FullCounts.all (fun c => c = 0)) = true ∧ FullCounts.length = RungLedger.length :=
  by decide

/-- **THE firstErr DODGE PER RUNG (the bank's misclassAt_firstErr_sat = false at
all 11 sampled rungs, in the ledger's order; `true` = the computed firstErr
errs point is DODGED):** the misclassification does NOT hold at the computed
firstErr at any sampled rung — the pick rides the intersection (the
selection-rule form's freedom), never the computed first. -/
def FirstErrDodge : List Bool := [true, true, true, true, true, true, true, true, true, true, true]

theorem firstErr_dodged_all :
    (FirstErrDodge.all id) = true ∧ FirstErrDodge.length = RungLedger.length :=
  by decide

/-- **THE BUDGET-FRAGILE RUNGS (s ≥ 4): NAMED, NOT CLAIMED.** At (8,4),
(10,4), (12,9), (12,10) the NEW/REPAIR intersection is EMPTY (the banked
negatives — the budget's fragile half); at (12,4) the NEW/REPAIR intersection
IS nonempty in the bank (count 48) but its rung sits at s = 4 ≥ 4, beyond the
budget envelope — named here, NOT claimed, and NOT in `DnfWindows`. -/
def FragileRungs : List (Nat × Nat) := [(8, 4), (10, 4), (12, 4), (12, 9), (12, 10)]

theorem fragile_named :
    FragileRungs.length = 5 ∧
    FragileRungs = [(8, 4), (10, 4), (12, 4), (12, 9), (12, 10)] ∧
    (FragileRungs.all (fun u => !(DnfWindows.any (fun v => v == u)))) = true :=
  by decide

/-- **THE PATTERN CLASS'S CONSTANT-TRUE TERM (PROVEN, kernel-checked over the
n = 8 enumeration):** the all-`*` full-width term is constant TRUE — the
pattern-form DNF class HAS the constant-TRUE term. -/
def allAny8 : List Lit := [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]

theorem allAny8_constTrue :
    ((inputsList 8).all (fun a => termSat allAny8 a)) = true :=
  by decide

/-- **THE GENERAL LEAN CLASS'S CONSTANT-FALSE MEMBERS (PROVEN, kernel-checked):**
a length-mismatched term is constant FALSE (`termSat`'s `|_, _ => false`)
— these ARE in the general Lean class and are NOT expressible in the pattern
form (full-width terms only; `termSat` binds literals POSITIONALLY, so the
duplicate-opposite-literal pair is NOT a constant-FALSE term but the ordinary
two-variable term). **THE DODGE STRUCTURE, NAMED:** the pattern class has NO
constant-FALSE term, so the S2 constant-FALSE-gate dodge has no direct DNF
analogue; the dodgers at the windows are the silent head/rest pairs at the
OFF-labeled errs points (a pair dodges iff its head is silent AND its rest is
silent there — the flat OR keeps any term's TRUE); the DODGE-FREE CORNER is
the singleton ON certificate `cert = {p}`. -/
theorem mismatched_constFalse : termSat [Lit.one] (bitsOf 8 0) = false :=
  by decide

/-- **THE (8,2) FIRSTERR DODGER EXHIBITS (PROVEN, kernel-checked — the bank's
named dodge witnesses, both cover forms):** the RUNG-UNION reading's firstErr
point is `00000000` (OFF-labeled, sat = 0) — there a pair dodges iff its head
is silent AND its rest is silent (the flat OR keeps any term's TRUE); the
bank's exhibits: the recorded head `*1******` is silent there, and the
dodging_rest_witness's exact-match OFF cert point pattern `10100000` is
silent there. The FINAL-STEP reading's firstErr point is `10100100`
(ON-labeled, sat = 1) — there a pair dodges iff it FIRES (value = label);
the bank's exhibit: the constant-TRUE head `********` fires everywhere, so
every pair headed by it dodges. THE HONEST NOTE: the exhibits are the (8,2)
rung's named witnesses (the generator-checked bank rows), banked as the
dodge structure's concrete texture — not a general claim. -/
theorem dodger8_2_RU_head_silent :
    termSat [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] (bitsOf 8 0) = false :=
  by decide

theorem dodger8_2_RU_rest_silent :
    termSat [Lit.one, Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero] (bitsOf 8 0) = false :=
  by decide

theorem dodger8_2_FS_head_fires :
    termSat [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] (bitsOf 8 164) = true :=
  by decide

theorem firstErr8_2_RU_off : satOfBits (bitsOf 8 0) = false :=
  by decide

theorem firstErr8_2_FS_on : satOfBits (bitsOf 8 164) = true :=
  by decide

/-- **THE PICKS' LABELS (PROVEN, kernel-checked; one per window where the pick
is OFF-labeled — the bank's dodge-free corner texture; the pick's label is
NOT load-bearing in the discharge — `RouteBDatumD` carries no label clause —
but it is banked for the record). -/
theorem pick8_2_off : satOfBits p8_2 = false :=
  by decide

theorem pick8_3_off : satOfBits p8_3 = false :=
  by decide

theorem pick10_2_off : satOfBits p10_2 = false :=
  by decide

theorem pick10_3_off : satOfBits p10_3 = false :=
  by decide

theorem pick12_2_off : satOfBits p12_2 = false :=
  by decide

theorem pick12_3_off : satOfBits p12_3 = false :=
  by decide

/-! ### 5. THE HONESTY LEDGER -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- the finite-class form: the six viable windows' deduped census classes
  (`headsN_S` — the recorded heads pools, 4 / 6 terms; `coverFSN_S` — the
  FINAL-STEP covers; `certN_S` — the entering certs; `pN_S` — the picks;
  `interIdxN_S` — the intersection points, the banked datum as literals) with
  the kernel-checked well-formedness, the covers' correctness on the entering
  certs, the picks' errs + freshness, the picks' intersection membership, and
  the whole emitted intersections' errs + freshness + counts;
- the DNF mirrors: `errsPointsD` / `allPairErrPointsD` (the computable
  filters), `MisclassAtPD` (the S0 obligation, pinned definitional to
  `B5C.certInvC_extend`'s `hF` load), `misclassD_of_allErr_member` (THE
  BANKED CHAIN — `B5L.misclassP_of_allErr_member`'s mechanism at the DNF
  class), the heads-restricted datum + the window lift
  (`misclassPD_of_heads_datum`), the freshness derivation `errs_not_in_certD`
  (never assumed), the selection-rule chain (`IntersectNonemptyD` /
  `constructive_sel_from_intersectionD`), and the per-window schema
  (`routeB_window_step_DNF` / `trackInvC_step_window_DNF`);
- the per-window S0 Route B closures: `routeB_win8_2`, `routeB_win8_3`,
  `routeB_win10_2`, `routeB_win10_3`, `routeB_win12_2`, `routeB_win12_3`
  (+ their `trackInvC_win*` forms) — the discharge at each emitted viable
  window: the intersection's nonemptiness (the emitted literals) + the two
  named loads ⟹ the misclassification at the entering point (via the lift)
  ⟹ the step closes.

**THE NAMED LOADS (hypothesis-form, precisely — never glossed as supplied):**
- per window: `DnfDatumN_S` (the bank's exact enumeration: every (F)-pair
  errs at the pick — the recorded heads × the ≤s-term pattern restpool) and
  `HeadsCompleteN_S` (every (F)-pair's head is recorded — the load whose
  content is the consumption itself, since the emitted pool is the RECORDED
  terms, not the 3^n census and the FULL reading is empty);
- per window: `hcert` — the entering cert's rung-s invariant (the receipts'
  antecedent; the rung the entering cert's resistance supports).

**THE HONEST SCOPE:** the schema form (the per-window discharge, never the
uniform claim — `schemaD_receipts` + `schemaD_not_uniform`); the FULL
reading's emptiness stated as the honest counterweight (`full_empty_all` —
the S2 negative generalizes to S0; the gap is selection-mechanism-shaped);
the dodge structure named (`allAny8_constTrue` + `mismatched_constFalse` —
the pattern class HAS constant-TRUE and HAS NO constant-FALSE; the silent
head/rest dodgers at the OFF-labeled errs points; the dodge-free corner =
the singleton ON cert; the firstErr dodged at every sampled rung —
`firstErr_dodged_all` — so the pick rides the intersection); the
budget-fragile rungs s ≥ 4 named and NOT claimed (`FragileRungs`; (12,4)'s
NEW/REPAIR intersection is nonempty in the bank but sits at s = 4 — beyond
the budget envelope, named not claimed). Out of window: `B5C.CertInvC`'s
resistance clause quantifies over ALL s-term DNFs (any term width), larger
n, asymptotics — the forms here are the window's own class, exactly as the
bank states. NO uniform ∀-s claim is made anywhere.

**The circle is unchanged. Toy-and-filter work only; every schema, measure,
predicate and datum above is a FILTER on the receipts and the banks, never a
claim about SAT or circuits. A rung that fails is a banked negative. There is
NO P = NP claim and NO P ≠ NP claim of any kind here or downstream. NO P vs
NP claim anywhere.**
-/

/-! THE AXIOM AUDIT (the receipt's kernel-checkability record; the prints run
at compile time — the actual axiom set is recorded by the prints; the
banked chain's footprint is `B5C.certInvC_extend`'s own (the named banked
step); no sorry, no new oracles introduced by this file. -/
#print axioms B5C.certInvC_extend
#print axioms B5C.trackInvC_step
#print axioms B5W.misclassD_of_allErr_member
#print axioms B5W.misclassPD_of_heads_datum
#print axioms B5W.constructive_sel_from_intersectionD
#print axioms B5W.routeB_window_step_DNF
#print axioms B5W.trackInvC_step_window_DNF
#print axioms B5W.routeB_win8_2
#print axioms B5W.routeB_win8_3
#print axioms B5W.routeB_win10_2
#print axioms B5W.routeB_win10_3
#print axioms B5W.routeB_win12_2
#print axioms B5W.routeB_win12_3
#print axioms B5W.trackInvC_win8_2
#print axioms B5W.trackInvC_win8_3
#print axioms B5W.trackInvC_win10_2
#print axioms B5W.trackInvC_win10_3
#print axioms B5W.trackInvC_win12_2
#print axioms B5W.trackInvC_win12_3

end B5W
