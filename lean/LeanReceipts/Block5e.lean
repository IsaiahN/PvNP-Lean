import LeanReceipts.Block5
import LeanReceipts.Block5c
import Mathlib.Tactic

/-!
# B5E — ROUTE B'S CORE IMPLICATION, ATTEMPTED (lean prep, step 2's Route B)

SCOPE: toy-invariant work only — the toy encoding's certificate algebra
(satOfBits / dnfVal / termSat / Lit / covers over fixed-width Bool lists).
NOT a complexity claim. There is NO P = NP and NO P != NP claim of any
kind here or downstream. Every shape predicate below is a FILTER — an
instrument for reading the receipts and the sweep, never a claim about
SAT.

WHAT THIS FILE ATTEMPTS (the reduction, banked as far as it honestly
goes): IF the sweep's data confirms the tower + OFF-ball shape
(`B5C.TowerBallShape`) and the entering point is an OFF point from the
ball adjacent to the tower's new tip (`B5C.TowerEnters`), THEN the Lean
work reduces to proving, for that entering point p,

    p ∉ cert ∧ p.length = n ∧
      ∀ t rest, rest.length = s → defPairF cert s t rest →
        dnfVal (t :: rest) p ≠ satOfBits p

— i.e. EXACTLY the per-instance body of `B5D.SelC` / the named sorry
`B5C.trackInvC_step_exists`'s conclusion. This file banks that
implication at THREE honesty levels:

1. **THE PROVABLE HALVES, CLOSED (zero hypotheses beyond the filters):**
   - the FRESHNESS half `p ∉ cert` and the LENGTH half `p.length = n`:
     both are DIRECT conjuncts of `TowerEnters` (the predicate carries
     them — read off, no work);
   - the OFF-side reorientation: `TowerEnters` carries
     `satOfBits p = false`, so the misclassification target
     `dnfVal (t :: rest) p ≠ satOfBits p` is EQUIVALENT to
     `dnfVal (t :: rest) p = true` — the pair must say TRUE on the OFF
     point (the err the selection needs);
   - the BALL-RADIUS DATA, PROVEN (`ball_radius_pos`, `ball_tail_diff`):
     the entering point is fresh and agrees with the ON tower point a on
     the `2 * k` head bits, so p ≠ a forces the ball's free region
     nonempty — there is a tail position `j` with `2 * k ≤ j < n` where
     p may differ from a. This is the datum the misclassification
     transfer rides on, and it is FREE (no empirical input).
2. **THE MISCLASSIFICATION TRANSFER, PROVEN CONDITIONALLY:** the shape
   mechanism, formalized: a term-list that (i) is FULL-WIDTH (every term
   has length n) and (ii) is HEAD-LOCKED (every fixed — non-`any` —
   literal of every term sits inside the tower's `2 * k` alternating
   head) and (iii) says TRUE on the ON tower point a, ALSO says TRUE on
   every ball point p around a (`termSat_congr`, `dnfVal_congr_ball`,
   then `misclass_of_headLocked` — all PROVEN). Combined with the
   (F)-pair's defining clause (`defPairF` ⇒ the pair defeats cert ⇒ it
   says TRUE on the ON tip a), this closes the hard half CONDITIONALLY
   on one datum: the pair is head-locked.
3. **THE HEAD-LOCK DATUM, STATED AS NAMED HELPERS (each its own sorry):
   - `tail_headLocked_of_shape` (D1): the OLD rung's s-term tail is
     head-locked — the sweep's term-shape datum for the WITNESS rows'
     tail terms;
   - `repair_headLocked_of_shape` (D2): the NEW repairing term (which
     label-covers `E(rest)`, `defPairF_coversE`) is head-locked — the
     sweep's term-shape datum for the WITNESS rows' new terms;
   - `ball_radius_covering` (D3): the SAME datum in its
     covering-number / packing packaging: every term of every (F)-pair
     is `Lit.any` beyond the tower head — "t's cube cannot pin a tail
     bit and still defeat the tower's ON points". A PROVEN bridge
     (`headLocked_of_covering`) converts D3 into exactly the head-lock
     the transfer consumes, so the sweep can instantiate EITHER
     packaging.
   Each sorry's comment names the empirical datum the sweep must
   confirm, and the falsifier that kills it.

ASSEMBLY: `towerEnters_selC` — the target theorem, closed from the
provable halves plus D1 + D2 (its only sorry-dependence); the variant
`towerEnters_selC_of_covering` assembles via D3 instead. From there:
`towerEnters_step` concludes the ACTUAL `TrackInvC (s + 1)` (riding
`B5C.trackInvC_step` verbatim), and `step_exists_of_towerEnters`
matches the named sorry `B5C.trackInvC_step_exists`'s statement at the
instance (cert, s, n) — so when the sweep confirms the shape data, the
selection argument reduces to confirming D1–D3's per-term literal
placements.

**POST-D-CHECKER REFORMULATION (the data-matched layer, banked at the
end of this file):** the D-checker's verdicts are in (Subagent P's
bank, record/data/d_checker_results.json — 11 runs, exit 0, the
rung_npar crosscheck 0 mismatches), and they RESHAPE the datum:
- **D-F1 FIRED**: the ABSOLUTE head-lock is dead — cover terms DO pin
  tail literals at (8,4), (10,4), (12,9), (12,10) (63 and 85
  tail-pinned placements at 2k = 10 at the n=12 WITNESS rungs; the
  deepest pinned literal P = 11 EXCEEDS the deepest extracted head),
  while D1/D2/D3 HOLD at (8,2), (8,3), (10,2), (10,3), (12,2), (12,3),
  (12,4).
- **THE ONE-NUMBER FORM** (P's finding): D1′ holds at tower depth 2k
  iff `2k > P` — the datum would need a 2k ≥ 12 head at n = 12, which
  the A-set's ON points do not exhibit.
- **D-F2 FIRED**: the whole-OFF-ball reading is dead — k_ball = 0
  everywhere (at n=12/s=9 only 23/38 OFF points agree with the tip even
  at 2k = 2). `BallAdj` is PER-ENTERING-POINT, which is correct as
  stated; the paper-form's single-ball picture is gone: the OFF
  structure is NOT one ball.
- Extraction: the strict common-prefix tower extraction is ambiguous at
  every rung (L = 0 — the first ON err is `01000…`); the usable
  extraction is the deepest `1010…` ON point — a valid tower witness
  for every k ≤ k_deep.
- No rung collapsed; every rung resolved WITNESS (the ν* = s+1 pattern
  re-confirmed at the toy windows).
THE REFORMULATED LAYER: the transfer engine re-parameterized to an
ARBITRARY certified head h (`dnfVal_congr_head`, `misclass_of_headH` —
the old k-forms stay as corollaries); the HYPOTHESIS-forms
`TailHeadLockedH` (D1′) / `RepairHeadLockedH` (D2′) consuming the
certified head datum; the data-matched wrappers `selC_dataMatched_gen`
/ `towerEnters_selC_dataMatched`; the pinning-frontier block
(`pinDepthOf` / `pinFrontierOf` / the `witnessCovers` slot /
`pinFrontier` / `D1OneNumberLaw`); and the batch-escape observation
`batchF_of_pairwiseData` (the per-pair form — see its doc for the
verdict). **THE NEW KEY QUESTION: the TOWER-DEPTH LAW** — does the
deepest ON tower grow with the rung fast enough to keep `2k > P`? (The
n=16 sweep's A-sets decide.)

**No P vs NP claim anywhere.**
-/

set_option maxHeartbeats 1000000

namespace B5E

open B5C Closure Step

/-! ### The congruence machinery (PROVEN): head-agreement transfers a
term's firing from the ON tip to the ball point -/

/-- **THE TERM CONGRUENCE (PROVEN):** a full-width term that fires on a
also fires on p, PROVIDED every fixed (non-`any`) literal of t sits at
an index where p agrees with a. This is the formal content of "the
tower structure means rest's terms behave predictably on the ball
points": whatever the term pins inside the agreement region carries
over verbatim; `Lit.any` literals fire on everything. -/
theorem termSat_congr (t : List Lit) : ∀ (a p : List Bool),
    t.length = a.length → a.length = p.length →
    (∀ i : Nat, i < t.length → t[i]? ≠ some Lit.any → p[i]? = a[i]?) →
    termSat t a = true → termSat t p = true := by
  induction t with
  | nil =>
    intro a p hla hlp _ hfire
    cases a with
    | nil =>
      cases p with
      | nil => rfl
      | cons y ys => simp at hlp
    | cons x xs => simp [termSat] at hfire
  | cons l ts ih =>
    intro a p hla hlp hag hfire
    cases a with
    | nil => simp [termSat] at hfire
    | cons x as =>
      cases p with
      | nil => simp at hlp
      | cons y ys =>
        have hla' : ts.length = as.length := by simpa using hla
        have hlp' : as.length = ys.length := by simpa using hlp
        simp only [termSat] at hfire
        rw [Bool.and_eq_true] at hfire
        obtain ⟨hlx, hts⟩ := hfire
        -- the tail: the fixed literals of ts sit at index i+1 of the
        -- full term, and the agreement shifts with them
        have hts' : termSat ts ys = true := by
          refine ih as ys hla' hlp' ?_ hts
          intro i hi hne
          have hlt : i + 1 < (l :: ts).length := by
            simp only [List.length_cons]; omega
          have hne1 : (l :: ts)[i + 1]? ≠ some Lit.any := by simpa using hne
          have h2 := hag (i + 1) hlt hne1
          simpa using h2
        -- the head: a fixed literal compares the two heads, which agree
        have hly : litSat l y = true := by
          cases l with
          | zero =>
            have h0 := hag 0 (by simp only [List.length_cons]; omega) (by simp)
            have hyx : y = x := by simpa using h0
            rw [hyx]; exact hlx
          | one =>
            have h0 := hag 0 (by simp only [List.length_cons]; omega) (by simp)
            have hyx : y = x := by simpa using h0
            rw [hyx]; exact hlx
          | any => exact litSat_any y
        simp only [termSat, hly, hts', Bool.true_and]

/-- **THE TRANSFER ENGINE, RE-PARAMETERIZED (PROVEN — post-D-checker):
the ARBITRARY-HEAD form.** The D-checker's data require the head depth
to be a free parameter — the CERTIFIED head h, not the entering point's
adjacency depth 2k (at the n=12 WITNESS rungs the cover terms pin
literals at positions 10–11 while the extractable heads stop at
2k = 10). The engine takes the head depth h and the head-agreement at h
as separate hypotheses. A full-width, h-head-locked term-list that says
TRUE on the ON tower point a says TRUE on every point p agreeing with a
on the first h bits. Note what is NOT needed: the alternation of
`IsTowerPoint` never enters — the transfer consumes only the
head-agreement plus the ON-ness of the tip (a ∈ cert, the pair defeats
cert). -/
theorem dnfVal_congr_head (h n : Nat) (a p : List Bool) (terms : List (List Lit))
    (ha : a.length = n) (hp : p.length = n)
    (hagree : ∀ i : Nat, i < h → p[i]? = a[i]?)
    (hlock : ∀ u ∈ terms, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < h)
    (hfire : dnfVal terms a = true) : dnfVal terms p = true := by
  obtain ⟨u, hu, hufire⟩ := List.any_eq_true.mp hfire
  obtain ⟨hul, hufix⟩ := hlock u hu
  have hufire' : termSat u p = true := by
    refine termSat_congr u a p (hul.trans ha.symm) (ha.trans hp.symm) ?_ hufire
    intro i hi hne
    exact hagree i (hufix i hi hne)
  exact List.any_eq_true.mpr ⟨u, hu, hufire'⟩

/-- **THE DNF CONGRUENCE (PROVEN — now the h := 2 * k instance of
`dnfVal_congr_head`):** the k-form kept verbatim for the original
assembly. A full-width, head-locked term-list that says TRUE on the ON
tower point a says TRUE on every ball point p around a. Head-locked =
every term has length n and every fixed literal of every term sits
inside the `2 * k` head. -/
theorem dnfVal_congr_ball (k n : Nat) (a p : List Bool) (terms : List (List Lit))
    (ha : a.length = n) (hp : p.length = n) (hball : BallAdj p a k)
    (hlock : ∀ u ∈ terms, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < 2 * k)
    (hfire : dnfVal terms a = true) : dnfVal terms p = true :=
  dnfVal_congr_head (2 * k) n a p terms ha hp (fun i hi => hball i hi) hlock hfire

/-- **THE MISCLASSIFICATION, CONDITIONALLY CLOSED (PROVEN):** the hard
half's conditional form. For an (F)-pair (t, rest) — which by
`defPairF`'s second clause DEFEATS cert, hence says TRUE on the ON tip
a ∈ cert — the head-locked transfer forces `dnfVal (t :: rest) p =
true`; since `TowerEnters` carries `satOfBits p = false`, the pair errs
on p: exactly the selection's misclassification clause. -/
theorem misclass_of_headLocked (cert : List (List Bool)) (s n : Nat) (p a : List Bool)
    (k : Nat) (t : List Lit) (rest : List (List Lit))
    (hA : a ∈ cert) (haT : satOfBits a = true) (halen : a.length = n) (hplen : p.length = n)
    (hoff : satOfBits p = false) (hball : BallAdj p a k)
    (hlock : ∀ u ∈ t :: rest, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < 2 * k)
    (hF : defPairF cert s t rest) :
    dnfVal (t :: rest) p ≠ satOfBits p := by
  have hfire : dnfVal (t :: rest) a = satOfBits a := hF.2 a hA
  rw [haT] at hfire
  have hp1 : dnfVal (t :: rest) p = true :=
    dnfVal_congr_ball k n a p (t :: rest) halen hplen hball hlock hfire
  rw [hoff, hp1]
  exact fun h => Bool.noConfusion h

/-! ### The ball's radius data (PROVEN, no empirical input) -/

/-- Agreement on every index of equal-length lists is equality
(the get?-form of list extensionality, local to keep the dependency
surface small). -/
theorem agree_eq : ∀ (a p : List Bool), a.length = p.length →
    (∀ i : Nat, i < a.length → p[i]? = a[i]?) → p = a := by
  intro a
  induction a with
  | nil =>
    intro p hlen _
    cases p with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x as ih =>
    intro p hlen h
    cases p with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := h 0 (by simp only [List.length_cons]; omega)
      have hyx : y = x := by simpa using h0
      have hlen' : as.length = ys.length := by simpa using hlen
      have h' : ∀ i : Nat, i < as.length → ys[i]? = as[i]? := by
        intro i hi
        have h1 := h (i + 1) (by simp only [List.length_cons]; omega)
        simpa using h1
      rw [hyx, ih ys hlen' h']

/-- **THE BALL'S RADIUS, PROVEN FREE:** the entering point p is fresh
(`p ∉ cert`, so `p ≠ a` against the ON tip a ∈ cert), has length n, and
agrees with a on the `2 * k` head bits — so the head CANNOT exhaust the
width: `2 * k < n`. The ball around the tip has a nonempty free tail
region. No empirical input: this follows from `TowerEnters`' own
conjuncts plus cert's uniformity (`CertInvC`'s first clause). -/
theorem ball_radius_pos (n : Nat) (p a : List Bool) (k : Nat)
    (hplen : p.length = n) (halen : a.length = n) (hball : BallAdj p a k) (hne : p ≠ a) :
    2 * k < n := by
  by_contra hle
  exact hne (agree_eq a p (halen.trans hplen.symm) (fun i hi => hball i (by omega)))

/-- **THE FREE BIT, EXHIBITED (PROVEN):** sharper than the radius —
there EXISTS a tail position `j` with `2 * k ≤ j < n` where p may
differ from a (else full agreement would force p = a, contradicting
freshness). This is the position class the paper-form's "free bit that
lands in the ball" lives in. Still no empirical input. -/
theorem ball_tail_diff (n : Nat) (p a : List Bool) (k : Nat)
    (hplen : p.length = n) (halen : a.length = n) (hball : BallAdj p a k) (hne : p ≠ a) :
    ∃ j : Nat, 2 * k ≤ j ∧ j < n ∧ p[j]? ≠ a[j]? := by
  by_contra hall
  push_neg at hall
  refine hne (agree_eq a p (halen.trans hplen.symm) ?_)
  intro i hi
  rcases Nat.lt_or_ge i (2 * k) with hlt | hge
  · exact hball i hlt
  · exact hall i hge (by omega)

/-! ### THE STRUCTURAL HELPERS (each its own named sorry — the sweep's
confirmation targets) -/

/-- **HEAD-LOCKED AT THE TOWER'S DEPTH-k HEAD:** a term is head-locked
when it is full-width (length n) and every fixed (non-`any`) literal
sits inside the tower's `2 * k` alternating head — i.e. the term is
`Lit.any` on the ENTIRE tail `2 * k ≤ j < n` (the ball's free region,
whose nonemptiness is PROVEN above: `ball_radius_pos`). -/
def HeadLockedAt (n k : Nat) (u : List Lit) : Prop :=
  u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < 2 * k

/-- **STRUCTURAL HELPER D1 — THE TAIL'S HEAD-LOCK (STATED, NOT PROVEN).
THE SWEEP'S CONFIRMATION TARGET: the WITNESS rows' TAIL terms.**
For every (F)-pair's old s-term tail `rest` (with
`rest.length = s`), every term of `rest` is head-locked at the tower
witness (a, k): full-width, and `Lit.any` on the whole tail
`2 * k ≤ j < n`.

WHAT THE SWEEP MUST CONFIRM (the datum this sorry consumes):
(i) the term-shape datum — for each surviving WITNESS row
    (s = 14..19, the tower + OFF-ball supports), the literal placement
    of each of the s tail terms: every non-`any` literal sits at a
    position < 2k (the tower head's length, per the ON skeleton's
    alternating prefix);
(ii) equivalently, the packing count — the ball's free radius
    `n − 2k` (PROVEN positive here: `ball_radius_pos`) exceeds the
    number of tail positions the old s-term rule can pin while staying
    correct on the tower's ON points.
HOW IT DIES (the rung-limit analysis): a single WITNESS row whose tail
term pins a literal at a tail position `j ≥ 2k` refutes D1 — then the
head-lock route closes and the misclassification must come from the
covering-number analysis alone (D3's refutation branch).

EMPIRICAL STATUS (the D-checker, Subagent P's bank,
record/data/d_checker_results.json): **FIRED — the ABSOLUTE form is
FALSIFIED.** Cover terms DO pin tail literals at (8,4), (10,4), (12,9),
(12,10) — 63 and 85 tail-pinned placements at 2k = 10 at the n=12
WITNESS rungs; the deepest pinned literal P = 11 EXCEEDS the deepest
extracted head. The datum HOLDS at (8,2), (8,3), (10,2), (10,3),
(12,2), (12,3), (12,4). THE ONE-NUMBER FORM (P's finding): D1′ holds at
tower depth 2k iff `2k > P`. The depth-conditional reformulation
`TailHeadLockedH` (D1′, below) supersedes this statement; it is kept as
the falsifier record. -/
theorem tail_headLocked_of_shape (cert : List (List Bool)) (s n : Nat)
    (rest : List (List Lit)) (hrest : rest.length = s)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert)
    (a : List Bool) (k : Nat) (ha : a ∈ cert) (haT : satOfBits a = true)
    (htow : IsTowerPoint a k) :
    ∀ u ∈ rest, HeadLockedAt n k u := by
  -- THE NAMED SORRY: consumes the sweep's term-shape datum (i)/(ii)
  -- above. The shape predicates are FILTERS — they carry no proof
  -- obligation; this is the one structural fact they do not determine.
  sorry

/-- **STRUCTURAL HELPER D2 — THE REPAIRING TERM'S HEAD-LOCK (STATED,
NOT PROVEN). THE SWEEP'S CONFIRMATION TARGET: the WITNESS rows' NEW
terms.** For every (F)-pair `(t, rest)` — whose new term t label-covers
`E(rest)` by `defPairF_coversE` (PROVEN in B5c) — the new term t is
head-locked at the tower witness (a, k): full-width, `Lit.any` on the
whole tail.

WHY THIS IS THE COVERING-NUMBER CONTENT (the paper-form's isodiametric
half): t repairs rest's errs ON cert (`coversE`); the datum says the
repair is achieved by fixing HEAD bits only. If t pinned a tail bit
`j ≥ 2k`, its cube would split the ball around the tip into the two
sub-balls at that bit — and staying correct on the tower's ON support
while covering `E(rest)` would over- or under-cover one of them (the
packing count: `s + 1` terms pin at most `s + 1` positions, the ball's
free radius `n − 2k` — PROVEN positive — exceeds what the pair can pin
at the sweep's data).

WHAT THE SWEEP MUST CONFIRM: the same per-term literal-placement datum
as D1, for the NEW term of each WITNESS row (the term that flips the
errs-set to covered): all its fixed literals at positions < 2k.
HOW IT DIES: a WITNESS row whose repairing term pins a tail literal —
the rung-limit analysis then decides whether the (F)-pair survives with
an off-ball-firing repair term.

EMPIRICAL STATUS (the D-checker, Subagent P's bank): **FIRED — the
ABSOLUTE form is FALSIFIED** at (8,4), (10,4), (12,9), (12,10) (see
D1's status note for the placements and the one-number form `2k > P`);
HOLDS at (8,2), (8,3), (10,2), (10,3), (12,2), (12,3), (12,4). The
depth-conditional reformulation `RepairHeadLockedH` (D2′, below)
supersedes this statement; it is kept as the falsifier record. -/
theorem repair_headLocked_of_shape (cert : List (List Bool)) (s n : Nat)
    (t : List Lit) (rest : List (List Lit)) (hrest : rest.length = s)
    (hF : defPairF cert s t rest)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert)
    (a : List Bool) (k : Nat) (ha : a ∈ cert) (haT : satOfBits a = true)
    (htow : IsTowerPoint a k) :
    HeadLockedAt n k t := by
  -- THE NAMED SORRY: consumes the sweep's term-shape datum for the new
  -- term (the covering-number / isodiametric datum above).
  sorry

/-- **STRUCTURAL HELPER D3 — THE COVERING-NUMBER PACKAGING (STATED, NOT
PROVEN).** The same head-lock datum as D1 + D2, stated in the
packing form the paper-form's Route B mechanism asks for: EVERY term of
every (F)-pair is full-width AND `Lit.any` on the entire tail
`2 * k ≤ j < n` — "t's cube cannot pin a tail bit and still defeat the
tower's ON points".

WHAT THE SWEEP MUST CONFIRM: per-term literal placements across BOTH
the new terms and the tail terms of the WITNESS rows (the union of
D1's and D2's data). The radius datum `2 * k < n` is PROVEN here
(`ball_radius_pos`); the tower depth `2k` and the placements are the
empirical content.
HOW IT DIES: any defeating pair with a tail-pinned literal.

EMPIRICAL STATUS (the D-checker, Subagent P's bank): **FIRED — the
ABSOLUTE form is FALSIFIED** at (8,4), (10,4), (12,9), (12,10); HOLDS
at (8,2), (8,3), (10,2), (10,3), (12,2), (12,3), (12,4). Superseded by
the depth-conditional layer (D1′ `TailHeadLockedH`, D2′
`RepairHeadLockedH`, and the one-number candidate law `D1OneNumberLaw`,
all below); kept as the falsifier record. -/
theorem ball_radius_covering (cert : List (List Bool)) (s n : Nat) (a : List Bool) (k : Nat)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert)
    (ha : a ∈ cert) (haT : satOfBits a = true) (htow : IsTowerPoint a k)
    (t : List Lit) (rest : List (List Lit)) (hrest : rest.length = s)
    (hF : defPairF cert s t rest) :
    ∀ u ∈ t :: rest, u.length = n ∧ ∀ j : Nat, 2 * k ≤ j → j < u.length → u[j]? = some Lit.any := by
  -- THE NAMED SORRY: the packing datum (the union of D1's and D2's).
  sorry

/-- **THE D3 → HEAD-LOCK BRIDGE (PROVEN):** the covering-number
packaging converts into exactly the head-lock the misclassification
transfer consumes — one line of contraposition per term. -/
theorem headLocked_of_covering (n k : Nat) (t : List Lit) (rest : List (List Lit))
    (hcov : ∀ u ∈ t :: rest, u.length = n ∧ ∀ j : Nat, 2 * k ≤ j → j < u.length → u[j]? = some Lit.any) :
    ∀ u ∈ t :: rest, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < 2 * k := by
  intro u hu
  obtain ⟨hul, hany⟩ := hcov u hu
  refine ⟨hul, fun i hi hne => ?_⟩
  by_contra hge
  exact hne (hany i (by omega) hi)

/-! ### THE ASSEMBLY: the target implication -/

/-- **THE TARGET THEOREM (the Lean prep deliverable).** From the shape
filters + the entering-point predicate, the `SelC` conclusion for
(cert, s, n) at the entering point p:

  (i)   `p ∉ cert` — DIRECT: `TowerEnters`' first conjunct (the
        freshness half; read off, no work);
  (ii)  `p.length = n` — DIRECT: `TowerEnters`' second conjunct (the
        uniformity half; read off, no work);
  (iii) the misclassification half — `TowerEnters`' OFF clause
        (`satOfBits p = false`) reorients the target to "the pair says
        TRUE on p"; the pair defeats cert, so it says TRUE on the ON
        tip a ∈ cert; the head-lock datum (D1 + D2, the sorries)
        head-locks `t :: rest`; the PROVEN congruence transfer
        (`misclass_of_headLocked`) carries the firing from the tip to
        the ball point p. The ball's radius (`ball_radius_pos`,
        `ball_tail_diff`) is PROVEN FREE from the filters.

POST-D-CHECKER NOTE (the conditionality, restated): this assembly's
D1 + D2 are the ABSOLUTE (2k-bound) forms — FALSIFIED at (8,4), (10,4),
(12,9), (12,10). The data-matched precondition is
`towerEnters_selC_dataMatched` below: D1′ (`TailHeadLockedH`) + D2′
(`RepairHeadLockedH`) at the CERTIFIED head + the per-entering-point
`BallAdj` (the correct reading — the whole-OFF-ball picture is dead,
k_ball = 0 everywhere). The n=12/s=9,10 data violate the precondition
at every extractable head (deepest head 2k = 10 < P = 11) — see
`batchF_of_pairwiseData` for the precise batch escape and
`D1OneNumberLaw` for the rung-limit question.
-/
theorem towerEnters_selC (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert) (hent : TowerEnters cert n p) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  unfold TowerEnters at hent
  obtain ⟨hfresh, hplen, hoff, a, ha, haT, k, htow, hball⟩ := hent
  refine ⟨hfresh, hplen, fun t rest hrest hF => ?_⟩
  -- the head-lock datum: D2 for the new term, D1 for the tail
  have hlock : ∀ u ∈ t :: rest, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < 2 * k := by
    intro u hu
    rcases List.mem_cons.mp hu with hfl | hu'
    · rw [hfl]
      exact repair_headLocked_of_shape cert s n t rest hrest hF hcert hshape a k ha haT htow
    · exact tail_headLocked_of_shape cert s n rest hrest hcert hshape a k ha haT htow u hu'
  exact misclass_of_headLocked cert s n p a k t rest ha haT (hcert.1 a ha) hplen hoff hball
    hlock hF

/-- **THE ALTERNATIVE ASSEMBLY (via the covering-number packaging):**
the same target theorem, with the head-lock datum supplied by D3
through the PROVEN bridge `headLocked_of_covering` — the sweep may
instantiate whichever packaging its data fit. -/
theorem towerEnters_selC_of_covering (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert) (hent : TowerEnters cert n p) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  unfold TowerEnters at hent
  obtain ⟨hfresh, hplen, hoff, a, ha, haT, k, htow, hball⟩ := hent
  refine ⟨hfresh, hplen, fun t rest hrest hF => ?_⟩
  have hlock := headLocked_of_covering n k t rest
    (ball_radius_covering cert s n a k hcert hshape ha haT htow t rest hrest hF)
  exact misclass_of_headLocked cert s n p a k t rest ha haT (hcert.1 a ha) hplen hoff hball
    hlock hF

/-! ### The downstream wiring (PROVEN, rides B5c verbatim) -/

/-- **THE STEP, FROM THE SHAPE (PROVEN, conditional on D1 + D2):** the
shape data + the entering point give the ACTUAL `TrackInvC (s + 1)` —
`B5C.trackInvC_step`'s selection hypothesis `hF` is discharged by
`towerEnters_selC`'s third clause, verbatim in form. -/
theorem towerEnters_step (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert) (hent : TowerEnters cert n p) :
    TrackInvC (s + 1) := by
  have hsel := towerEnters_selC cert s n p hcert hshape hent
  exact trackInvC_step cert s n p hcert hsel.1 hsel.2.1 hsel.2.2

/-- **THE NAMED SORRY'S STATEMENT, CONDITIONALLY (PROVEN wiring):**
`B5C.trackInvC_step_exists`'s statement at the instance (cert, s, n),
with the witness p taken from the entering-point predicate. When the
sweep confirms the shape + head-lock data, this is exactly the
exhibition the selection argument needs. -/
theorem step_exists_of_towerEnters (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hshape : TowerBallShape cert) (hent : TowerEnters cert n p) :
    ∃ q : List Bool, q ∉ cert ∧ q.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) q ≠ satOfBits q :=
  ⟨p, towerEnters_selC cert s n p hcert hshape hent⟩

/-- **THE BATCH PLUG-IN (PROVEN):** the entering point as a singleton
batch — `BatchNew`'s length/freshness clause from `TowerEnters`' first
two conjuncts, the internal-separation clause vacuous for a singleton,
the cross-separation clause from `p ∉ cert` via
`Step.offSeparated_of_ne` (the Block4 wiring, reused verbatim). Feeds
`B5C.trackInvC_step_batch` / `B5D.SelCBatch`'s one-point reduction. -/
theorem towerEnters_batch (cert : List (List Bool)) (n : Nat) (p : List Bool)
    (hent : TowerEnters cert n p) : BatchNew cert n [p] := by
  unfold TowerEnters at hent
  obtain ⟨hfresh, hplen, hoff, a, ha, haT, k, htow, hball⟩ := hent
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨hplen, hfresh⟩
  · intro q hq r hr hne
    rw [List.mem_singleton] at hq hr
    subst hq
    subst hr
    exact absurd rfl hne
  · intro q hq b hb
    rw [List.mem_singleton] at hq
    subst hq
    exact Step.offSeparated_of_ne (fun he => hfresh (by rw [he]; exact hb))

/-! ### THE REFORMULATED LAYER (post-D-checker): the data-matched
conditional form of the helpers

The D-checker's verdicts (Subagent P's bank, 11 runs, exit 0, the
rung_npar crosscheck 0 mismatches) reshape the head-lock datum:
D1/D2/D3 HOLD at (8,2), (8,3), (10,2), (10,3), (12,2), (12,3), (12,4)
and are FALSIFIED at (8,4), (10,4), (12,9), (12,10) — with the
ONE-NUMBER FORM: D1′ holds at tower depth 2k iff `2k > P`
(`pinFrontier`). This layer states the helpers in exactly that form:
HYPOTHESES consuming the certified head datum (never proven from
nothing), the transfer engine re-parameterized to an arbitrary head h,
the data-matched wrapper, the pinning-frontier block, and the precise
batch-escape observation. The kernel-clean content above is untouched;
the absolute-form helpers are kept as the falsifier record. -/

/-- **THE ARBITRARY-HEAD HEAD-LOCK (the re-parameterized predicate):**
the certified head depth h is a PARAMETER — `HeadLockedAt n k u` is the
h := 2 * k instance (pinned definitional below). -/
def HeadLockedAtH (n h : Nat) (u : List Lit) : Prop :=
  u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < h

/-- The parameterization pin: the original k-form IS the h := 2 * k
instance of the arbitrary-head form (definitional). -/
theorem headLockedAt_h (n k : Nat) (u : List Lit) :
    HeadLockedAt n k u ↔ HeadLockedAtH n (2 * k) u := Iff.rfl

/-- **THE MISCLASSIFICATION AT AN ARBITRARY CERTIFIED HEAD (PROVEN):**
the conditional hard half in the data-matched parameterization. For an
(F)-pair (t, rest) whose terms are ALL head-locked at the certified
head h (D1′ + D2′), and a point p agreeing with the ON tip a on the
first h bits (the per-entering-point adjacency datum, read AT h), the
pair errs on p. The old k-form `misclass_of_headLocked` is the
h := 2 * k instance with the agreement supplied by `BallAdj`. -/
theorem misclass_of_headH (cert : List (List Bool)) (s n h : Nat) (p a : List Bool)
    (t : List Lit) (rest : List (List Lit))
    (hA : a ∈ cert) (haT : satOfBits a = true) (halen : a.length = n) (hplen : p.length = n)
    (hoff : satOfBits p = false) (hagree : ∀ i : Nat, i < h → p[i]? = a[i]?)
    (hlock : ∀ u ∈ t :: rest, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < h)
    (hF : defPairF cert s t rest) :
    dnfVal (t :: rest) p ≠ satOfBits p := by
  have hfire : dnfVal (t :: rest) a = satOfBits a := hF.2 a hA
  rw [haT] at hfire
  have hp1 : dnfVal (t :: rest) p = true :=
    dnfVal_congr_head h n a p (t :: rest) halen hplen hagree hlock hfire
  rw [hoff, hp1]
  exact fun h2 => Bool.noConfusion h2

/-- **THE ADJACENCY-DEPTH BRIDGE (PROVEN):** the per-entering-point
`BallAdj` at witness depth k supplies the head-agreement at ANY certified
head h ≤ 2 * k — the depths compose, and this is exactly where the
data bind: k_ball = 0 everywhere says the adjacency datum is SCARCE
(at n=12/s=9 only 23/38 OFF points agree with the tip even at 2k = 2),
so the certified head h must be served by an entering point whose
adjacency depth reaches it. -/
theorem hagree_of_ballAdj (p a : List Bool) (k h : Nat) (hball : BallAdj p a k)
    (hle : h ≤ 2 * k) : ∀ i : Nat, i < h → p[i]? = a[i]? :=
  fun i hi => hball i (by omega)

/-- **STRUCTURAL HELPER D1′ — THE TAIL'S HEAD-LOCK AT THE CERTIFIED
HEAD (HYPOTHESIS-FORM, NOT A THEOREM — the datum is empirical).**
Parameterized by the witness depth k (head length 2 * k): every term of
every s-term tail is full-width and fixes no literal at position
≥ 2 * k. THE D-CHECKER'S VERDICT: HOLDS at (8,2), (8,3), (10,2),
(10,3), (12,2), (12,3), (12,4); FALSIFIED at (8,4), (10,4), (12,9),
(12,10). THE ONE-NUMBER FORM (P's finding): holds at 2k iff
`2k > pinFrontier n s` (`D1OneNumberLaw` below). -/
def TailHeadLockedH (s n k : Nat) : Prop :=
  ∀ rest : List (List Lit), rest.length = s → ∀ u ∈ rest, HeadLockedAt n k u

/-- **STRUCTURAL HELPER D2′ — THE REPAIRING TERM'S HEAD-LOCK AT THE
CERTIFIED HEAD (HYPOTHESIS-FORM, NOT A THEOREM).** For every (F)-pair
(whose new term label-covers `E(rest)` by `defPairF_coversE`), the new
term is head-locked at the certified head. Same D-checker verdicts and
the same one-number form as D1′. -/
def RepairHeadLockedH (cert : List (List Bool)) (s n k : Nat) : Prop :=
  ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
    defPairF cert s t rest → HeadLockedAt n k t

/-- **THE DATA-MATCHED WRAPPER, ARBITRARY-HEAD FORM (PROVEN):** the
target implication with the conditionality EXACTLY in the data-matched
shape: D1′ + D2′ at the certified head h (the hypotheses), the
per-entering-point head-agreement at h, and the OFF/freshness/uniformity
halves read from the entering-point data. At h := 2 * k with the
agreement from `BallAdj` this is `towerEnters_selC_dataMatched`; with h
deeper than the entering point's adjacency depth, `hagree` must come
from a deeper per-entering-point adjacency datum (the k_ball = 0 data
say this is a BINDING constraint: adjacency at the certified head is
scarce). -/
theorem selC_dataMatched_gen (cert : List (List Bool)) (s n h : Nat) (p a : List Bool)
    (hcert : CertInvC s n cert)
    (hd1 : ∀ rest : List (List Lit), rest.length = s →
      ∀ u ∈ rest, HeadLockedAtH n h u)
    (hd2 : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → HeadLockedAtH n h t)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hagree : ∀ i : Nat, i < h → p[i]? = a[i]?) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  refine ⟨hfresh, hplen, fun t rest hrest hF => ?_⟩
  have hlock : ∀ u ∈ t :: rest, u.length = n ∧ ∀ i : Nat, i < u.length → u[i]? ≠ some Lit.any → i < h := by
    intro u hu
    rcases List.mem_cons.mp hu with hfl | hu'
    · rw [hfl]; exact hd2 t rest hrest hF
    · exact hd1 rest hrest u hu'
  exact misclass_of_headH cert s n h p a t rest ha haT (hcert.1 a ha) hplen hoff hagree
    hlock hF

/-- **THE DATA-MATCHED WRAPPER, k-FORM (PROVEN):** the reformulated
target at the data's own parameterization — the certified head datum is
the witness depth k (head length 2 * k), D1′ + D2′ are the
hypothesis-forms above, and the per-entering-point `BallAdj` (correct
as stated: the OFF structure is NOT one ball) supplies the agreement at
2 * k. This is the honest precondition the n=16 sweep tests; the
n=12/s=9,10 data VIOLATE it at every extractable head (deepest head
2 * k = 10 < P = 11). -/
theorem towerEnters_selC_dataMatched (cert : List (List Bool)) (s : Nat) (n : Nat)
    (p a : List Bool) (k : Nat)
    (hcert : CertInvC s n cert)
    (hd1 : TailHeadLockedH s n k) (hd2 : RepairHeadLockedH cert s n k)
    (ha : a ∈ cert) (haT : satOfBits a = true)
    (hfresh : p ∉ cert) (hplen : p.length = n) (hoff : satOfBits p = false)
    (hball : BallAdj p a k) :
    p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  refine ⟨hfresh, hplen, fun t rest hrest hF => ?_⟩
  have hlock : ∀ u ∈ t :: rest, HeadLockedAt n k u := by
    intro u hu
    rcases List.mem_cons.mp hu with hfl | hu'
    · rw [hfl]; exact hd2 t rest hrest hF
    · exact hd1 rest hrest u hu'
  exact misclass_of_headLocked cert s n p a k t rest ha haT (hcert.1 a ha) hplen hoff hball
    hlock hF

/-! #### The pinning-frontier block (FILTERS-level; the one-number datum) -/

/-- The pin test (FILTERS, computable): a term PINS position i when its
literal there is fixed (non-`any`). -/
def optPin : Option Lit → Bool
  | some Lit.any => false
  | _ => true

/-- The deepest position a single term pins (FILTERS, computable). -/
def pinDepthOf (u : List Lit) : Nat :=
  ((List.range u.length).filter (fun i => optPin u[i]?)).foldr Nat.max 0

/-- The deepest position any term of a cover pins (FILTERS, computable)
— the definitional content of "<the deepest position any s-cover term
pins>". -/
def pinFrontierOf (covers : List (List Lit)) : Nat :=
  (covers.map pinDepthOf).foldr Nat.max 0

/-- THE OPEN SLOT (FILTERS): the rung's WITNESS cover terms, as recorded
in Subagent P's bank (record/data/d_checker_results.json). NOT populated
in this artifact — `pinFrontier` consumes this slot and reads 0 until
the D-checker's rows are loaded. -/
def witnessCovers (_n _s : Nat) : List (List Lit) := []

/-- **pinFrontier (FILTERS-level):** the deepest position any s-cover
term pins at the rung (n, s) — the D-checker's one-number datum.
OBSERVED MULTiset across the toy rungs (P's finding): 2, 5, 7, 5, 6, 2,
5, 6, 11, 11 — with 11 at the n=12 WITNESS rungs, where 2k = 10: the
deepest pinned literal EXCEEDS the deepest extracted head.
THE HONESTY NOTE: NO GROWTH LAW IS STATED. The near-linear island-start
law is the falsified cautionary precedent; the points do not support a
clean law, so the only candidate form banked is the ONE-NUMBER LAW
below (`D1OneNumberLaw`), which is a candidate, not a theorem. -/
def pinFrontier (n s : Nat) : Nat := pinFrontierOf (witnessCovers n s)

/-- **THE CANDIDATE LAW (FILTERS; stated, NOT proven):** the P data's
one-number form — D1′ holds at tower depth 2k iff `2 * k > pinFrontier
n s`. At n = 12 the datum would need a 2k ≥ 12 head, which the A-set's
ON points do not exhibit (the deepest extracted head is 2k = 10).
**THE NEW KEY QUESTION (the rung-limit question, now precise): does the
deepest ON tower grow with the rung fast enough to keep `2 * k >
pinFrontier n s`? The n = 16 sweep's A-sets decide.** Meaningful once
the `witnessCovers` slot is populated from the D-checker's bank. -/
def D1OneNumberLaw (s n : Nat) : Prop :=
  ∀ k : Nat, TailHeadLockedH s n k ↔ 2 * k > pinFrontier n s

/-! #### The batch-escape observation (the honest escape candidate) -/

/-- **THE BATCH-ESCAPE OBSERVATION (PROVEN, the precise form).** The
batch (F)-condition's point-existential sits INSIDE the per-pair
quantifier, so the head-lock datum it consumes is PER-PAIR: for each
(F)-pair, SOME OFF batch point + SOME head witness locking THAT pair's
terms. **THE VERDICT: the batch form DOES structurally evade the
single-head lock at the (F)-condition level** — the one-point form's
precondition (one entering point + one head `2k > P` serving ALL pairs
simultaneously, via `towerEnters_selC_dataMatched`) is strictly
stronger; the erring point may vary per (F)-pair, so no single head
must exclude the rung-wide pinning frontier. Whether per-pair
(point, head) witnesses EXIST at the rungs where the one-point
precondition fails (n=12/s=9,10) is the empirical question.
CAVEAT (the B5D wrinkle, still binding): this observation discharges
only the (F)-condition's shape; constructing the batch itself
(`BatchNew`'s freshness/separation for the collected points) remains a
separate obligation — the per-pair witnesses' points need not be
mutually fresh/separable, and `B5D.selCBatch_of_selC`'s one-point
reduction does not run backwards. -/
theorem batchF_of_pairwiseData (cert : List (List Bool)) (s n : Nat)
    (batch : List (List Bool)) (hcert : CertInvC s n cert) (hbat : BatchNew cert n batch)
    (hpair : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s → defPairF cert s t rest →
      ∃ p ∈ batch, satOfBits p = false ∧ ∃ a ∈ cert, satOfBits a = true ∧ ∃ k : Nat,
        BallAdj p a k ∧ (∀ u ∈ t :: rest, HeadLockedAt n k u)) :
    ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → ∃ p ∈ batch, dnfVal (t :: rest) p ≠ satOfBits p := by
  intro t rest hrest hF
  obtain ⟨p, hpb, hoff, a, ha, haT, k, hball, hlock⟩ := hpair t rest hrest hF
  exact ⟨p, hpb, misclass_of_headLocked cert s n p a k t rest ha haT (hcert.1 a ha)
    (hbat.1 p hpb).1 hoff hball hlock hF⟩

end B5E
