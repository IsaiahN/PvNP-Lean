import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5f
import LeanReceipts.Block5j
import Mathlib.Tactic

/-!
# B5L — Q1b: THE DATA-SUPPLY QUESTION AT THE COMPUTED ERRS POINT

THE QUESTION (in effect terms, from B5J's bank): Block5j's constructive
selection delivers the entering point `p := firstErr n cover` (COMPUTED over
the finite enumeration of all `2 ^ n` inputs), with freshness `p ∉ cert`
DERIVED (`B5J.errs_not_in_cert`) and length DERIVED (by construction), and it
NAMES the misclassification half as the data obligation
`B5J.MisclassAt cert s n cover` (= `B5F.certInvAC0_extend`'s `hF` load at
`p`, pinned by `Iff.rfl`): every (F)-pair `(g, rest)` errs at `p`. Q1b: does
the available data/structure SUPPLY `MisclassAt` at the computed errs point?

THE ANALYSIS'S TERRAIN, WORKED THROUGH AND BANKED HERE:

(a) THE TRAJECTORY'S HAMMING-1 SIGNATURE SUPPLIES NOTHING. The errs point's
    adjacency to a cert point constrains NOTHING about any circuit's value at
    `p`: the certificate-side facts (the cover's correctness on cert, the
    Hamming-1 profile) pin the circuits' values on CERT'S POINTS only, and
    `p ∉ cert` is precisely the freshness B5J derived. Nothing in this file
    rides the signature, and no placement transfer is reinstated (the
    placement datum is FALSIFIED at all sampled S2 windows — the B5F/B5I/B5J
    banks; the head's own form `B5J.fresh_not_full_agree` stands).

(b) THE COVER'S STRUCTURE SUPPLIES ONE HALF OF ONE CASE — THE CLEAN ONE.
    The pair circuit's value at `p` is the head gate OR the rest
    (`evalRich_pairCirc_or`, definitional). Two err cases at the cover's errs
    point (`cover_err_cases`): OVER-prediction (cover TRUE, sat FALSE) and
    UNDER-prediction (cover FALSE, sat TRUE).
    * THE OVER-PREDICTION TRANSFER (`over_pred_pair_errs`, PROVEN): if the
      pair's REST says TRUE at `p` and `sat p = false`, the pair errs at `p`
      REGARDLESS of the head gate `g` (`TRUE || x = true ≠ false`). So
      `MisclassAtP` holds at `p` for EVERY (F)-pair whose rest says TRUE
      there — packaged as `misclassP_of_restTrue` from the supplier
      `RestTrueAt cert s p` (HYPOTHESIS-FORM, never a theorem): the (F)-pairs'
      rests' values at `p` are UNCONSTRAINED by the certificate-side facts.
      THE HONEST CONCLUSION (b): the over-prediction case's transfer works
      ONLY on that unconstrained condition; the cover's own over-prediction
      says NOTHING about the rests' values at `p` (the cover is NOT among the
      cert-defeating rests, and the cover's correctness on cert pins cert's
      points only).
    * THE UNDER-PREDICTION CASE'S CONDITIONAL (`under_pred_pair_errs_iff`,
      PROVEN, as an IFF): at an ON-labeled point where the rest says FALSE,
      the pair errs IFF the head gate `g` ALSO says FALSE — so the supplier
      for the under case is `PairFalseAt cert s p` (BOTH gates of every
      (F)-pair false at `p`; HYPOTHESIS-FORM), which is STRICTLY STRONGER
      than the cover's own under-prediction: the pair's top OR keeps any
      gate's TRUE. `misclassP_of_pairFalse` banks the transfer at that
      strength, and the conditionality is never glossed: the cover saying
      FALSE where sat = TRUE supplies NOTHING about the pairs by itself.

(c) THE SELECTION-RULE FORM — THE LOOP'S FREEDOM TO PICK THE RIGHT errs
    POINT. The misclassification obligation is per-point; the loop may pick
    ANY errs point. Banked here:
    * `MisclassAtP cert s p` — the per-point form (defeq to `B5J.MisclassAt`
      at `p := firstErr n cover`, pinned by `misclassAtP_firstErr_iff`);
    * the computable toy-scale filters over a GIVEN pair sample `pairs`
      (the census scope supplies the enumeration; the sample's completeness
      over the (F)-pairs is an explicit hypothesis, never assumed):
      `errsPoints` (the cover's errs-set, the literal filter form, = B5J's
      `errsFilter`), `pairErrPoints` (the union: points where SOME sampled
      pair errs), `allPairErrPoints` (the INTERSECTION: points where EVERY
      sampled pair errs — the `MisclassAtP` candidates);
    * the lift `misclassP_of_allErr_member`: intersection membership +
      the sample's completeness over the (F)-pairs ⟹ `MisclassAtP`;
    * the selection-rule form `constructive_sel_with_choice`: GIVEN a picked
      errs point carrying the misclassification, the step closes with the
      freshness DERIVED (never assumed) — the pick's provenance is exactly
      the datum the data must supply;
    * `constructive_sel_from_intersection`: the pick riding the
      intersection's nonemptiness (`IntersectNonempty`) — the selection-rule
      form stated over the computable filters;
    * `firstErr_in_errsPoints`: the COMPUTED point is always an errs point
      (the loop's exhibit is in the errs-set), so the intersection question
      at the computed point is exactly `MisclassAtP cert s (firstErr n
      cover)`;
    * `step_from_choice` / `trackInvAC0_step_choice`: the chosen point plugs
      into `B5F.certInvAC0_extend` — the loop's step closes from the union
      at ANY picked errs point, not only the first.

THE VERDICT (the analysis's honest conclusion, named not claimed): the
available data/structure does NOT supply `MisclassAt` at the computed errs
point. The over-prediction transfer closes the obligation exactly on the
unconstrained condition `RestTrueAt` (the rests' values at `p`), the
under-prediction transfer closes it exactly on the stronger unconstrained
condition `PairFalseAt` (both gates' values at `p`), and no certificate-side
fact pins either. Whether the intersection (the (F)-pairs' err-points ∩ the
cover's errs-set) is nonempty at a window is an EMPIRICAL question: the
instrument's job (the toy-scale fraction check over the census-enumerated
pairs at n = 6/8, s = 1..3 — the s2_sweep scope, whose deduped class lists
are the natural samples). B5J's gap is NARROWED, not closed: it reduces to
exactly the rest-value condition at the errs point.

THE HONESTY RULES: the under-prediction case's conditionality is STATED as
an iff and its supplier is named at its true strength, never glossed as
supplied. No placement claim is reinstated. Every definition is a FILTER on
the receipts, never a claim about SAT or circuits; a rung that fails is a
banked negative. **There is NO P = NP claim and NO P != NP claim of any kind
here or downstream. NO P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000

namespace B5L

open B5F B5J Step

/-! ### 1. THE PER-POINT MISCLASSIFICATION FORM -/

/-- **THE PER-POINT MISCLASSIFICATION OBLIGATION** (the loop's freedom: the
obligation is per-point, so the loop may pick ANY errs point carrying it —
defeq to `B5F.certInvAC0_extend`'s `hF` load at any fixed `p`). -/
def MisclassAtP (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    evalRich (pairCirc g rest) p ≠ satOfBits p

/-- **THE PACKAGING PIN (PROVEN, definitional):** the per-point form at the
COMPUTED errs point IS `B5J.MisclassAt cert s n cover` exactly. -/
theorem misclassAtP_firstErr_iff (cert : List (List Bool)) (s n : Nat)
    (cover : Ac0Rich) :
    MisclassAtP cert s (firstErr n cover) ↔ MisclassAt cert s n cover :=
  Iff.rfl

/-! ### 2. THE PAIR'S VALUE AT A POINT: THE HEAD GATE OR THE REST -/

/-- The pair circuit's evaluation at `p` (definitional; B5F's
`evalRich_pairCirc`, restated as this file's working form). -/
theorem pairCirc_eval_or (g : MidRich) (rest : Ac0Rich) (p : List Bool) :
    evalRich (pairCirc g rest) p = (midEvalR g p || evalRich rest p) :=
  rfl

/-- **THE ERRS DICHOTOMY AT A COVER'S ERRS POINT (PROVEN):** a point errs the
cover in exactly one of two cases — OVER-prediction (the cover says TRUE
where sat = FALSE) or UNDER-prediction (the cover says FALSE where sat =
TRUE). No third case. -/
theorem cover_err_cases (cover : Ac0Rich) (p : List Bool)
    (herr : evalRich cover p ≠ satOfBits p) :
    (evalRich cover p = true ∧ satOfBits p = false) ∨
    (evalRich cover p = false ∧ satOfBits p = true) := by
  cases hc : evalRich cover p
  · cases hs : satOfBits p
    · rw [hc, hs] at herr
      exact absurd rfl herr
    · exact Or.inr ⟨rfl, rfl⟩
  · cases hs : satOfBits p
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hc, hs] at herr
      exact absurd rfl herr

/-! ### 3. THE OVER-PREDICTION LEMMA (the clean case) AND THE
       UNDER-PREDICTION CASE'S HONEST CONDITIONAL -/

/-- **THE OVER-PREDICTION LEMMA (PROVEN — the clean case, formalized):** the
pair's value at `p` is the head gate OR the rest; if the REST says TRUE at
`p` and `sat p = false`, the pair errs at `p` REGARDLESS of the head gate
`g` — `TRUE || x = true ≠ false`. The pair need not even be an (F)-pair:
the transfer's hypothesis is exactly the rest's value at `p`. -/
theorem over_pred_pair_errs (g : MidRich) (rest : Ac0Rich) (p : List Bool)
    (hrest : evalRich rest p = true) (hsat : satOfBits p = false) :
    evalRich (pairCirc g rest) p ≠ satOfBits p := by
  rw [pairCirc_eval_or, hrest, hsat]
  cases midEvalR g p <;> simp

/-- **THE UNDER-PREDICTION CASE'S HONEST CONDITIONAL (PROVEN, as an iff):**
at an ON-labeled point (`sat p = true`) where the rest says FALSE, the pair
errs at `p` IFF the head gate `g` ALSO says FALSE — the pair's top OR keeps
any gate's TRUE, so BOTH gates must say FALSE. The conditionality is stated,
never glossed. -/
theorem under_pred_pair_errs_iff (g : MidRich) (rest : Ac0Rich) (p : List Bool)
    (hrest : evalRich rest p = false) (hsat : satOfBits p = true) :
    evalRich (pairCirc g rest) p ≠ satOfBits p ↔ midEvalR g p = false := by
  rw [pairCirc_eval_or, hrest, hsat]
  cases h : midEvalR g p <;> simp

/-! ### 4. THE SUPPLIER CONDITIONALS (hypothesis-form) AND THE TRANSFERS -/

/-- **THE OVER-SUPPLIER (HYPOTHESIS-FORM, NOT A THEOREM — the datum is
UNCONSTRAINED by the certificate-side facts):** every (F)-pair's REST says
TRUE at `p`. This is exactly the condition the over-prediction transfer
consumes; the cover's own over-prediction at `p` says NOTHING about the
rests' values there (the cover is NOT among the cert-defeating rests, and
the certificate-side facts pin the circuits' values on cert's points only,
while `p ∉ cert` — the freshness B5J derived). -/
def RestTrueAt (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    evalRich rest p = true

/-- **THE OVER-PREDICTION TRANSFER (PROVEN — the clean case at the
supplier's strength):** at an OFF-labeled errs point, `RestTrueAt` supplies
the FULL misclassification obligation — every (F)-pair errs at `p`, whatever
its head gate. -/
theorem misclassP_of_restTrue (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (hsat : satOfBits p = false) (hrest : RestTrueAt cert s p) :
    MisclassAtP cert s p := by
  intro g rest _hsize hpf
  exact over_pred_pair_errs g rest p (hrest g rest _hsize hpf) hsat

/-- **THE UNDER-SUPPLIER (HYPOTHESIS-FORM, NOT A THEOREM — the datum is
UNCONSTRAINED by the certificate-side facts, and STRICTLY STRONGER than the
cover's own under-prediction):** every (F)-pair says FALSE on BOTH of its
gates at `p` — the head gate AND the rest (the pair's top OR keeps any
gate's TRUE, so one gate's falsity is not enough). -/
def PairFalseAt (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    midEvalR g p = false ∧ evalRich rest p = false

/-- **THE UNDER-PREDICTION TRANSFER (PROVEN, the honest conditional):** at an
ON-labeled errs point, `PairFalseAt` supplies the FULL misclassification
obligation. THE HONEST NOTE: the cover's own under-prediction at `p` (the
cover says FALSE where sat = TRUE) is NOT this condition and implies nothing
about it — the transfer's cost is BOTH gates' values at `p` for EVERY
(F)-pair, an unconstrained datum. -/
theorem misclassP_of_pairFalse (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (hsat : satOfBits p = true) (h : PairFalseAt cert s p) :
    MisclassAtP cert s p := by
  intro g rest _hsize hpf
  obtain ⟨hg, hr⟩ := h g rest _hsize hpf
  rw [pairCirc_eval_or, hg, hr, hsat]
  simp

/-! ### 5. THE TOY-SCALE FILTERS (computable, decidable at the toy scale) -/

/-- Extraction from `List.all` (the small reader this file's filters
consume; stated locally so the proofs rest on this file's own kernel
checks). -/
theorem all_extract {α : Type} (q : α → Bool) : ∀ (l : List α), l.all q = true →
    ∀ x : α, x ∈ l → q x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y ys ih =>
    intro hall x hx
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hall.1
    · exact ih hall.2 x hx'

/-- **THE COVER'S ERRS-SET, THE LITERAL FILTER FORM (FILTERS, computable):**
the enumerated width-`n` points that err the cover — over `B5J.inputsList`
(the complete finite enumeration, `B5J.mem_inputsList`), the same filter
`B5J.errsFilter_eq_filter` pins `B5J.errsFilter` to. -/
def errsPoints (n : Nat) (cover : Ac0Rich) : List (List Bool) :=
  (inputsList n).filter (fun a => !(evalRich cover a == satOfBits a))

/-- **THE TWO ERRS-SET FORMS AGREE (PROVEN):** the literal filter form IS
B5J's `errsFilter` (the loop's errs frame). -/
theorem errsPoints_eq_errsFilter (n : Nat) (cover : Ac0Rich) :
    errsPoints n cover = errsFilter n cover :=
  (errsFilter_eq_filter n cover).symm

set_option linter.unusedVariables false in
/-- **ERRS-SET MEMBERSHIP IS ERRS (PROVEN):** a member of the cover's
errs-set errs the cover. -/
theorem errs_of_errsPoints_mem (n : Nat) (cover : Ac0Rich) (p : List Bool)
    (hplen : p.length = n) (hmem : p ∈ errsPoints n cover) :
    evalRich cover p ≠ satOfBits p := by
  rw [errsPoints, List.mem_filter] at hmem
  exact bool_bne hmem.2

set_option linter.unusedVariables false in
/-- **THE (F)-PAIRS' ERR-POINTS, THE UNION (FILTERS, computable, decidable
at the toy scale):** over a GIVEN pair sample `pairs`, the enumerated width-
`n` points where SOME sampled pair errs. THE SAMPLE'S STATUS: the census
scope supplies the enumeration (the s2_sweep's deduped class lists are the
natural samples); the sample's completeness over the (F)-pairs is an
explicit hypothesis at the lift (`misclassP_of_allErr_member`), never
assumed. (`cert` and `s` are carried for signature parity — the sample's
pairs already carry their (F)-data; the lift consumes them.) -/
def pairErrPoints (cert : List (List Bool)) (s : Nat)
    (pairs : List (MidRich × Ac0Rich)) (n : Nat) : List (List Bool) :=
  (inputsList n).filter (fun p =>
    pairs.any (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p))

set_option linter.unusedVariables false in
/-- **THE INTERSECTION (FILTERS, computable, decidable at the toy scale):**
over a GIVEN pair sample `pairs`, the enumerated width-`n` points where
EVERY sampled pair errs — the `MisclassAtP` candidates. THE INTERSECTION
QUESTION, STATED: is `allPairErrPoints cert s pairs n ∩ errsPoints n cover`
nonempty at a window? Empirical at the census scope; the selection-rule form
below consumes exactly its nonemptiness. -/
def allPairErrPoints (cert : List (List Bool)) (s : Nat)
    (pairs : List (MidRich × Ac0Rich)) (n : Nat) : List (List Bool) :=
  (inputsList n).filter (fun p =>
    pairs.all (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p))

/-- Membership in the union, in the filter's own terms (PROVEN). -/
theorem mem_pairErrPoints (cert : List (List Bool)) (s : Nat)
    (pairs : List (MidRich × Ac0Rich)) (n : Nat) (p : List Bool)
    (hplen : p.length = n) :
    p ∈ pairErrPoints cert s pairs n ↔
      pairs.any (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p) = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨mem_inputsList n p hplen, h⟩

/-- Membership in the intersection, in the filter's own terms (PROVEN). -/
theorem mem_allPairErrPoints (cert : List (List Bool)) (s : Nat)
    (pairs : List (MidRich × Ac0Rich)) (n : Nat) (p : List Bool)
    (hplen : p.length = n) :
    p ∈ allPairErrPoints cert s pairs n ↔
      pairs.all (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p) = true := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨mem_inputsList n p hplen, h⟩

/-- **THE COMPUTED POINT IS AN ERRS POINT (PROVEN):** the loop's exhibit
`firstErr n cover` is always a member of the cover's errs-set (at a
nonempty errs-set) — so the intersection question AT the computed point is
exactly `MisclassAtP cert s (firstErr n cover)`. -/
theorem firstErr_in_errsPoints (n : Nat) (cover : Ac0Rich)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a) :
    firstErr n cover ∈ errsPoints n cover := by
  obtain ⟨a, halen, herr⟩ := hnonempty
  have hba : bitsOf n (valOf a) = a := by rw [← halen]; exact bitsOf_valOf a
  have herr' : evalRich cover (bitsOf n (valOf a)) ≠ satOfBits (bitsOf n (valOf a)) := by
    rw [hba]
    exact herr
  have hmem1 := mem_errsIdx_of_err n cover (valOf a)
    (by rw [← halen]; exact valOf_lt a) herr'
  have hne : errsIdx n cover ≠ [] := by
    intro hnil
    rw [hnil] at hmem1
    simp at hmem1
  have hmem2 := firstErrIdx_mem n cover hne
  have hb := (List.mem_filter.mp hmem2).2
  refine List.mem_filter.mpr
    ⟨mem_inputsList n (firstErr n cover) (bitsOf_length n (firstErrIdx n cover)), ?_⟩
  show !(evalRich cover (bitsOf n (firstErrIdx n cover))
      == satOfBits (bitsOf n (firstErrIdx n cover))) = true
  exact hb

/-! ### 6. THE LIFT: THE SAMPLE'S INTERSECTION → THE ∀-FORM -/

set_option linter.unusedVariables false in
/-- **THE LIFT (PROVEN):** if the pair sample is COMPLETE over the
(F)-pairs (every (F)-pair is IN the sample — the census enumeration's
completeness clause, an explicit hypothesis), then membership in the
intersection at `p` IS the misclassification obligation `MisclassAtP cert s
p`. This is the bridge from the toy-scale computable filters to the data
obligation `certInvAC0_extend` consumes. -/
theorem misclassP_of_allErr_member (cert : List (List Bool)) (s n : Nat)
    (pairs : List (MidRich × Ac0Rich)) (p : List Bool) (hplen : p.length = n)
    (hcomplete : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → (g, rest) ∈ pairs)
    (hmem : p ∈ allPairErrPoints cert s pairs n) :
    MisclassAtP cert s p := by
  have hcond := (List.mem_filter.mp hmem).2
  intro g rest hsize hpf heq
  have hin : (g, rest) ∈ pairs := hcomplete g rest hsize hpf
  have hq := all_extract (fun pr => evalRich (pairCirc pr.1 pr.2) p != satOfBits p)
    pairs hcond (g, rest) hin
  rw [heq] at hq
  simp at hq

/-! ### 7. THE SELECTION-RULE FORM (the loop's freedom to pick the RIGHT
       errs point) -/

/-- **THE INTERSECTION QUESTION, AS A NAMED STATEMENT:** the (F)-pairs'
err-points ∩ the cover's errs-set is nonempty — the datum the selection-rule
form consumes. -/
def IntersectNonempty (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich)
    (pairs : List (MidRich × Ac0Rich)) : Prop :=
  ∃ p : List Bool, p ∈ errsPoints n cover ∧ p ∈ allPairErrPoints cert s pairs n

set_option linter.unusedVariables false in
/-- **THE SELECTION-RULE FORM (PROVEN — the loop's freedom):** the
constructive step closes from a PICKED errs point carrying the
misclassification — the pick may be ANY errs point, not only the first; the
pick's provenance (WHICH errs point, and why it carries the
misclassification) is exactly the datum the data must supply, and the
freshness half stays DERIVED from the cover's correctness (`errs_not_in_cert`),
never assumed. -/
theorem constructive_sel_with_choice (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hpick : ∃ p : List Bool, p.length = n ∧ evalRich cover p ≠ satOfBits p ∧
      MisclassAtP cert s p) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ MisclassAtP cert s p := by
  obtain ⟨p, hplen, herr, hm⟩ := hpick
  exact ⟨p, errs_not_in_cert hcorrect herr, hplen, hm⟩

/-- **THE SELECTION-RULE FORM AT THE INTERSECTION (PROVEN):** the pick riding
the intersection's nonemptiness: given the sample complete over the
(F)-pairs and the intersection nonempty, the loop can pick the RIGHT errs
point (any member of the intersection errs the cover AND every sampled pair,
hence every (F)-pair via the lift) and the step closes with the freshness
DERIVED. THE HONEST LOAD: `hcomplete` (the census enumeration's
completeness over the (F)-pairs) and `hpick` (the intersection's
nonemptiness) are the two empirical data this route consumes — neither is
supplied by the structure. -/
theorem constructive_sel_from_intersection (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich) (pairs : List (MidRich × Ac0Rich))
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hcomplete : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → (g, rest) ∈ pairs)
    (hpick : IntersectNonempty cert s n cover pairs) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧ MisclassAtP cert s p := by
  obtain ⟨p, hmemC, hmemA⟩ := hpick
  have hplen : p.length = n := inputsList_uniform n p (List.mem_filter.mp hmemC).1
  have herr := errs_of_errsPoints_mem n cover p hplen hmemC
  exact constructive_sel_with_choice cert s w n cover hcorrect
    ⟨p, hplen, herr, misclassP_of_allErr_member cert s n pairs p hplen hcomplete hmemA⟩

/-- **THE LOOP'S STEP AT THE CHOSEN POINT (PROVEN):** the picked errs point
plugs into `B5F.certInvAC0_extend` — the loop's step closes from the union
(construction: freshness + length; data: the misclassification) at ANY
picked errs point, not only the first. -/
theorem step_from_choice (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hplen : p.length = n)
    (hperr : evalRich cover p ≠ satOfBits p)
    (hm : MisclassAtP cert s p) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ [p]) :=
  certInvAC0_extend cert s w n p hcert (errs_not_in_cert hcorrect hperr) hplen hm

/-- **THE STEP IN `TrackInvAC0`'S OWN TERMS, AT THE CHOSEN POINT (PROVEN)** —
the constructive route's conditional closure, one step of the loop, with the
pick free to be the RIGHT errs point. -/
theorem trackInvAC0_step_choice (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich) (p : List Bool)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hplen : p.length = n)
    (hperr : evalRich cover p ≠ satOfBits p)
    (hm : MisclassAtP cert s p) : TrackInvAC0 (s + 1) :=
  ⟨w, n, cert ++ [p], step_from_choice cert s w n cover p hcert hcorrect hplen hperr hm⟩

/-! ### 8. THE TOY DEMO (smoke test only — the defs ARE computable; the real
       enumeration at the census windows is the instrument's job) -/

/-- A demo gate reading wire 0 (fires iff the wire-0 bit is TRUE). -/
def demoG0 : MidRich := MidRich.mk [0] [false, true] rfl (by simp)

/-- A demo gate reading wire 1 (fires iff the wire-1 bit is TRUE). -/
def demoG1 : MidRich := MidRich.mk [1] [false, true] rfl (by simp)

/-- The demo rest: the empty circuit (constant FALSE; richSize 0). -/
def demoRest0 : Ac0Rich := Ac0Rich.mk []

/-- The demo cover: the empty circuit (constant FALSE — it UNDER-predicts
every ON-labeled point). -/
def demoCover : Ac0Rich := Ac0Rich.mk []

/-- The demo pair sample: two single-gate pairs over the size-0 rest (with
the empty certificate, every pair is vacuously an (F)-pair). -/
def demoSample : List (MidRich × Ac0Rich) :=
  [(demoG0, demoRest0), (demoG1, demoRest0)]

-- The toy window's labels (n = 2; the language's decode over 2 bits).
#eval (inputsList 2).map (fun p => satOfBits p)

-- The demo cover's errs-set (constant FALSE: the errs are the ON-labeled points).
#eval errsPoints 2 demoCover

-- The union: points where SOME demo pair errs.
#eval pairErrPoints [] 0 demoSample 2

-- The INTERSECTION: points where EVERY demo pair errs — the MisclassAtP candidates.
#eval allPairErrPoints [] 0 demoSample 2

-- The toy-scale fraction tuple (the instrument's shape, at n = 2):
-- (the cover's errs count, the union's count, the intersection's count).
#eval ((errsPoints 2 demoCover).length,
       (pairErrPoints [] 0 demoSample 2).length,
       (allPairErrPoints [] 0 demoSample 2).length)

/-! ### 9. THE HONESTY LEDGER (what closed, what the analysis concluded) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the per-point form: `MisclassAtP` with the packaging pin
  `misclassAtP_firstErr_iff` (definitional — the per-point form at the
  computed errs point IS `B5J.MisclassAt cert s n cover`);
- the pair's value form `pairCirc_eval_or` (the head gate OR the rest) and
  the errs dichotomy `cover_err_cases` (over-prediction ∨ under-prediction,
  no third case);
- the over-prediction lemma `over_pred_pair_errs` (the clean case: the rest
  TRUE at an OFF-labeled point ⟹ the pair errs REGARDLESS of the head gate —
  the pair need not even be an (F)-pair), and the under-prediction case's
  honest conditional `under_pred_pair_errs_iff` (the pair errs IFF the head
  gate ALSO says false — both gates' falsity needed);
- the supplier conditionals and the transfers: `RestTrueAt` /
  `misclassP_of_restTrue` (the over case's supplier at its true strength),
  `PairFalseAt` / `misclassP_of_pairFalse` (the under case's supplier —
  strictly stronger than the cover's own under-prediction; the
  conditionality is stated, never glossed);
- the toy-scale computable filters: `errsPoints` (= `B5J.errsFilter`, with
  `errsPoints_eq_errsFilter` and `errs_of_errsPoints_mem`),
  `pairErrPoints` (the union) and `allPairErrPoints` (the INTERSECTION),
  with both membership lemmas and the computed point's membership
  `firstErr_in_errsPoints`;
- the lift `misclassP_of_allErr_member` (intersection membership + the
  sample's completeness over the (F)-pairs ⟹ `MisclassAtP`);
- the selection-rule form: `IntersectNonempty` (the intersection question as
  a named statement), `constructive_sel_with_choice` (the step closes from a
  PICKED errs point, freshness DERIVED),
  `constructive_sel_from_intersection` (the pick riding the intersection's
  nonemptiness), and the step at the chosen point
  (`step_from_choice`, `trackInvAC0_step_choice`).

**THE DATA-SUPPLY QUESTION'S ANSWER (the analysis's honest conclusion):**
NO available datum supplies `MisclassAt` at the computed errs point.
- The over-prediction case transfers EXACTLY on the unconstrained condition
  `RestTrueAt cert s p` — the (F)-pairs' rests' values at `p`. The
  certificate-side facts (the cover's correctness on cert, the Hamming-1
  profile) pin the circuits' values on cert's points only, and `p ∉ cert`;
  the cover is NOT among the cert-defeating rests; its own over-prediction
  at `p` says nothing about the rests. The condition is hypothesis-form,
  never a theorem.
- The under-prediction case transfers EXACTLY on the stronger unconstrained
  condition `PairFalseAt cert s p` — BOTH gates of every (F)-pair false at
  `p`; the cover's own falsity there implies nothing about it. Stated as an
  iff, never glossed as supplied.
- The selection-rule form narrows the question to an empirical one: whether
  `allPairErrPoints cert s pairs n ∩ errsPoints n cover` is nonempty at a
  window, over a sample complete (or faithful enough) over the (F)-pairs.
  B5J's gap is NARROWED to exactly the rest-value condition at the errs
  point, NOT closed by structure.

**THE INSTRUMENT'S PLAN (the next session's opener, if the Lean time ran
out):** at the s2_sweep census windows (n = 6/8, w = 2, s = 1..3; the deduped
class lists — 164/298 gates, and the size-s circuit lists — are the natural
samples): (i) enumerate the (F)-pairs `(g, rest)` (`richSize rest = s` and
`defPairF3` — the pair DEFEATS cert; the census's loop covers are the
generator, extended to the full enumerated class for completeness); (ii) at
each rung's loop cover, compute `firstErr` and the fraction of (F)-pairs
that err there (the Lean defs `pairErrPoints` / `allPairErrPoints` are the
exact form; the #evals above exercise the code at n = 2); (iii) check the
intersection `allPairErrPoints ∩ errsPoints` at each rung: nonempty ⟹ the
selection-rule form closes the step GIVEN the sample's completeness over the
(F)-pairs; empty ⟹ the gap is REAL at the window and the banked negative
names its shape (which pairs dodge `firstErr` — the rest-value condition
failing). The toy window n = 2 demo above is the smoke test, never a
window.

**The circle is unchanged. Toy-and-filter work only; every schema, measure,
predicate and datum above is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. A rung that fails is a banked negative. There
is NO P = NP claim and NO P != NP claim of any kind here or downstream. NO
P vs NP claim anywhere.**
-/

end B5L
