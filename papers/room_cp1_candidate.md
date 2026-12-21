# ROOM CP-1 — present a co-located axis-2 toy candidate (four cells on one ¬Q witness)

**Said first — ceiling, stamp, and scope, BEFORE any search or verdict:** `AXIS-2 CO-LOCATION ASSESSED-IN-BANKED-TOY-RECEIPTS`. Document-only: no kernel build, no detector build, no Lean build, no candidate banked, no search executed, no record appended, no commit, no other file written. Scratch (none needed) would be under `C:/Users/Admin/Documents/PvNP-thread/cp1/` only. A positive would be **SUPPLIED-AT-TOY-GRADE only** and would still be passed to the GQ-5 gate with the kernel build a **separate later room**; a negative is a named obstruction, never an absence proof (Fig 8 :39). Two grades never merged (Rule 10/11); no circuit lower bound attempted or banked (route ceiling). NO P=NP / P≠NP claim. The kernel is the arbiter (not invoked).

**STAMP, stated plainly (reasoning developed below): STAMP B — `CO-LOCATION-IMPOSSIBLE-AT-TOY`.** The specific obstruction is **`currency mismatch of the comparison cell`, compounded by `CV-1 conversion gap` and `SA-1 F3-by-stipulation`**: the strongest candidate assembled from banked receipts co-locates the finder, the action-count recursion, the exact-count theorem and the exact bound on one ¬Q witness (`InstrumentSchemaToy`), **but its comparison that marks the witness as ¬Q is an error outcome (`countDisagree`/`trueErr`), not the action count (`countSteps`) the same recursion books** — the action count is witness-*invariant* (it scans `n+2` points for honest members and violators alike, `gap_exact` :207–214). No banked action-currency comparison distinguishes the ¬Q witness; making one would require relabeling the mismatch count (SG-1 trap), stipulating a wrongness weight/density (SA-1 F3), or importing a non-scalar error→action conversion rate (CV-1 `NOT SEARCHED-with-reason`, four borders unmet, scalar forms killed by `no_faithful_scalarization`). G3 reason also fires: the candidate's only action numbers are the **instrument's own declared price** (`actions n = 2n+4`; Flattening's `|envelopeL| ≤ P×(n+1)`), not a witness-matched signature field.

---

## 1. THE CP-1 GATES, RESTATED VERBATIM BEFORE ANY SEARCH

Quoted verbatim from `papers/room_registrations.md`, **ROOM CP-1**, lines 2614–2619:

> **2614** - DECIDES: can a TOY candidate be presented that co-locates all four GQ-5 axis-2 cells on ONE ¬Q witness with matched definitions in the ACTION currency - (i) act recursion for a named finder, (ii) exact-count theorem, (iii) exact bound `B(·)`, (iv) a comparison receipt INDEPENDENTLY DERIVED in action currency (NOT a true-error count relabeled, NOT stipulated by defining the density)? Outcomes A != B: (A) present the candidate with its four cells and non-stipulation derivation, name it before any build, and pass it to the GQ-5 gate - then the kernel build is a SEPARATE later room; (B) no such candidate can be presented - stamp CO-LOCATION-IMPOSSIBLE-AT-TOY with the specific obstruction (currency mismatch of comparison cell / incompatible definitions / conversion gap CV-1). A positive is SUPPLIED-AT-TOY-GRADE only, never general; slot ii stays OWED.
>
> **2615** - REFUTER before search: SG-1 (Run 1813) - three cells exist (Flattening act+count+B, GC-1 B) but each on a different object; ExtrapolationToy's 4>2 is a TRUE-ERROR mismatch, not actions; CV-1 (Run 1811) - universal conversion rate mint-owed, four borders (BGS/RR94/Mahaney/Ladner) unmet; TwoCurrencies 1493 scalarization ban; SA-1 F3-by-stipulation kill (Action>=T+1 true because lambda>=1); FOI/R3 screen; GQ-5 axis-2 SIGNATURE-GAP-NAMED at TOY retained; GQ-5 gate - detector build only after a candidate presents all four fields.
>
> **2616** - FIFTH-FAILURE: distinct from SG-1 (which found cells on different objects and named the gap) - this room attempts the PRESENTATION, not another census; if the candidate is a relabeling of ComposedInstrumentToy's pair price with no new derivation, stamp B with G3 reason (instrument price != candidate signature field).
>
> **2617** - PRE-REGISTRATION: name the ¬Q witness, the step model, the exact-count, the bound, and the comparison's INDEPENDENT action-currency derivation BEFORE search; state which CV-1 border the derivation must dodge.
>
> **2618** - SHADOW: a stipulated comparison is F3 (SA-1); a relabeled error count is the SG-1 trap; a positive is TOY only; no general claim; no circuit bound; kernel arbiter; no claim imported.
>
> **2619** - Status: REGISTERED, OPEN, UNBANKED (2026-12-20, user direction). Artifact: papers/room_cp1_candidate.md. no claim.

### 1.1 PRE-REGISTRATION — named BEFORE search (the five items + the CV-1 border)

The candidate to be tested is named here, before any cell is scored, so a later retelling cannot launder a refused reading into a presentation:

1. **The ¬Q witness `w`.** `witnessS : Fin 7 → Bool` (`ExtrapolationToy.lean` :73, the x=6-only subsample), carried as `violatingObject` with `qViolated : ¬ Q violatingObject` (`ComposedInstrumentToy.lean` :101/:111). The quantified-schema host is `violatorMask n` (`InstrumentSchemaToy.lean` :138) with `qViolated : ∀ n, ¬ Qn n (violatorMask n)` (:223).
2. **The step model.** The declared-encoding loop of `InstrumentSchemaToy`: `countDisagree` (:117) and its lockstep step counter `countSteps` (:91, `countSteps (k+1) = countSteps k + 1`). (The alternative host, Flattening's fuel-indexed `runFrom`/`stepL`/`pathsL` :100/:208/:215, is tested in §3.1 and refused: `uniLearner` is an argmin-by-comparison, not an `Adaptive` strategy.)
3. **The exact-count theorem.** `actionsErr_formula : ∀ n, actionsErr n = n + 2` (:249) with `actionsErr n = countSteps (domainSize n)` (:97) and `err_learner_violator : ∀ n, err n (learner n (violatorMask n)) = n + 2` (:200); at Fin-8, `partial_slack_real : trueErr toyTarget (uniLearner toyTarget witnessS) = 4` (`ExtrapolationToy` :93) against `opt_attained = 2` (:85).
4. **The bound.** `B(n) = actions n = 2*n + 4` (`actions_formula` :253), exact function of n, actions coordinate held apart from `bits n = (n+3)*(n+2)` (:242). (Flattening's alternative `B(P,n) = P×(n+1)` at :456.)
5. **The comparison's claimed INDEPENDENT action-currency derivation — with its pre-registered test.** Claim to test: `actionsViolation(A, w) = actionsLearner n + actionsErr n = 1 + (n+2) = n+3` (:104/:95/:249) is an action count, so `act(A,w) ⋛ B(n)` could be an action comparison. **Pre-registered discriminating test (fixed now, before scoring): does this action quantity differ between a Q-holder (`honestMask`) and the ¬Q witness (`violatorMask`)?** If it is witness-invariant, the quantity cannot mark ¬Q and the comparison collapses to the error outcome — STAMP B. Predicted outcome: B (the quantity is invariant; only `err`/`trueErr` differs).
6. **The CV-1 border the derivation must dodge.** The error→action comparison must **not** be a single scalar (`actions = κ · err`, a monotone `act = f(err)`, or any one-figure collapse) — that is exactly the killed faithful-scalarization form (`TwoCurrencies.no_faithful_scalarization` :251–255 via `(2,0)`/`(0,1)`; Fig 12 :130; CV-1 `room_cv1_currency_conversion.md` §7.2 Horn A) — and it must **not** be a stipulated per-instrument rate declared universal (CV-1 `NOT SEARCHED-with-reason`: the universal conversion form is OPEN, "NO FIGURE LINE FIXES THE RATE", record line 23354). At general grade the map would additionally have to dodge the four field borders — non-relativizing (BGS 1975), non-natural (RR94), density-consistent (Mahaney 1982), landscape-consistent (Ladner 1975), record line 23356 — all four unmet in CV-1 §8.4. **The derivation must dodge the scalarization kill and the universal-rate border; it dodges neither.**

### 1.2 The field being presented (GQ-5 §6 :123/:129; §9 :163/:165, verbatim)

> **§6 axis 2 :123:** "No opened source attaches `act`/`B` to a `¬Q` witness. Row 18 receipt: 'Reading forced; no general Q priced in actions.' Row 39 carries error, not actions; TwoCurrencies/Flattening/GC-1 price other objects (§5)".
>
> **§6 axis 2 :129:** "a future row must supply, attached to a named violator-shaped witness, (i) one `act` definition — a recursion counting the named finder's steps in a declared step model; (ii) one exact-count theorem `act(A, w) = v`; (iii) one bound function `B(n)` (exact, not bare 'poly') with its comparison receipt — three receipts at TOY grade, definitions matched to the witness's finder".
>
> **§9 :163:** "next piece = one form-supplying TOY row: an `act` recursion for a named finder (the row-39 learner shape is the natural first host) + exact-count theorem + exact bound `B(·)` with comparison receipt, definitions matched to the witness. This is a mint owed, not a search".
>
> **§9 :165:** "Full detector: registerable only after a single presented candidate carries all four fields ... A partial detector consuming fields 1+4 only ... must stamp itself partial — a two-field check is not a signature check."

**Rules read (verbatim substance):** Rule 11 (`OWF_WORKING_METHOD.md`:144) "Room gates are Tether criteria (distinct closure, DECIDES outcomes differ, fifth-failure distinctness, shadow before search), not user whim." Rule 10 scoped (:145) "Dependency forcing ≠ supplying; structural exhibition = supplying at its grade … when the exhibition checks (kernel receipt at stated grade, definitions matched)" — a genuine exhibition is supplied at its grade, but another object's declared price is not this witness's field. Axis principle (:146) "Highest is axis-relative; name the axis … in every 'highest' claim" — every form claim below names its grade axis (TOY / TOY-SCHEMA / general).

**G1/G2 gate check (Rule 11):** closure distinct from SG-1 (which named the gap on four objects; this room attempts the presentation on one witness) and from GQ-5 (specification) and from a detector build (no build here). A != B: outcome A would present a witness-matched action comparison and fire the GQ-5 gate; outcome B names the obstruction and mint. Different next pieces → the test runs.

---

## 2. TETHER — QUOTED VERBATIM, BEFORE ANY VERDICT

- **Fig 9 :60 (file 507):** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 12 :125–130 (file 823–828), verbatim:** "125 A composition costs in two currencies, and they do not add. / 126 Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them / 127 and will not notice the shortfall. It proposes arrangements it cannot afford to test, and the budget is what decides how much of the space is reached at all. / 128 The two readings come apart in both directions. A long chain of cheap parts is expensive to describe and may cost one action to refute. A short arrangement / 129 over a costly operand is cheap to state and may take a whole budget to settle. Neither figure predicts the other, so both are read or the choice is made blind. / 130 Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."
- **Fig 12 :5–8 (file 703–706), verbatim:** "5 A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording. / 6 collapse 6: the flat formula / 7 collapse 7: the free bond / 8 grounded: the priced bond"
- **Fig 2 :40 (file 90):** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- **Fig 8 :39 (file 421):** "So a search that finds nothing is never a proof of absence."
- **Fig 6 :21 (file 290):** "MINT composes inside the closure and can never add an atom."
- **Fig 14 :61–88 (file 1060–1087), verbatim:** "61 The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes. / 62 ONE WEB, TWO INSTRUMENTS, TWO PROJECTIONS / 63 THE WEB / 64 one discrete node space; one budget; / 65 one canonical check. No order, no / 66 single path through it: a web. / 67 No canonical order. No single path. / 68 The readings project it; none of them / 69 is it. (the mapping is a web, not a tree) / 70 THE PATH - the function-arrangement's projection / 71 a function on the nodes, one successor, / 72 carrying a well-founded ranking. The / 73 budget spends along the ranking. / 74 forced gradient; no branching; the / 75 potential contracts toward the sink. / 76 the discarded branching re-enters / 77 as the un-ranked remainder. / 78 the forced reading / 79 THE TREE - the relation-arrangement's projection / 80 a relation on the nodes, many / 81 successors, acceptance existential / 82 over the branches. The verifier is / 83 canonical; the search is not. / 84 relational branching; existential over / 85 the branches; the verifier smooth, poly. / 86 the branching reading / 87 The difference lives in the reading, not in the nodes: the two projections are the same web, / 88 and the complementarity is the instruments' independence."

**Strain tests (applied after the census, §3):**
1. Fig 12 :125–130 governs this room's quantity directly. An error count (`trueErr = 4`, `err = n+2`) is a *different* quantity from an action count (`countSteps`, `scanSteps`, `|envelopeL|`); crediting the former as the latter is the "summing them into one figure" error of :130 in reverse.
2. Fig 9 :60: a banked action count (scanSteps, envelope length) is a filter/budget object; a verdict (a presented candidate) needs a witness-matched comparison contact. A filter cannot hand down the presentation.
3. Fig 8 :39: an action-currency comparison NOT FOUND attached to this ¬Q witness is scoped to the opened banked receipts, never ABSENT.
4. Fig 2 :40: Flattening, TwoCurrencies, ExtrapolationToy, InstrumentSchemaToy and ComposedInstrumentToy agree on the two-currency/boundary grammar because they are one corridor evidence pool — one witness, not five independent confirmations.
5. Fig 6 :21: composing the banked receipts cannot add the missing witness-matched action comparison; it is not an atom in any receipt's closure. A composition that lacks the comparison bond lacks the field (:5–8).
6. Fig 14 :61–88: the path-count/envelope/step-count reading of the toy is one projection (:70–78); the error-outcome reading that marks the ¬Q witness is another (:79–86); they are the same web under two instruments and are never averaged. What distinguishes the witness lives in the error reading; the action reading does not see it.

---

## 3. BANKED TOY RECEIPTS — exact def/theorem names + line refs, TOY only

Every item below is **TOY or TOY-SCHEMA grade only**; no item is re-run, re-derived, or promoted.

### 3.1 `lean/Flattening.lean` — TOY (step model, exact count, exact bound, action comparison — on the wrong object)

- Step model / finder recursion: **:100** `def runFrom (s : Adaptive Q A B) (O : Oracle Q A) : Nat → List A → List A` (fuel-indexed next-query action step); **:108** `def run`; **:112** `def runOut`; **:199** `def queryAtL`; **:208** `def stepL`; **:215** `def pathsL`; **:221** `def treeL`; **:226** `def envelopeL`.
- Exact count / bound: **:444** `theorem envelopeL_length_le_tree`; **:449** `theorem envelopeL_length_le`; **:456** `theorem envelopeL_length_le_paths_mul … (envelopeL s as n).length ≤ (treeL s as n).length * (n + 1)` — `B(P,n) = P × (n+1)`; **:466** `theorem flattened_query_count … (queryPhase O (envelopeL s as n)).length = (envelopeL s as n).length`.
- Toy facts: **:616** `theorem toy_path_count : (treeL toyS toyAs 3).length = 7 := by decide`; **:625** `toy_envelope = [0,1,2]`; **:653** `toy_all_oracles : ∀ O, flatRun toyS O (envelopeL toyS toyAs 3) 3 = some (runOut toyS O 3)`; **:660** `theorem toy_overhead : (run toyS O1 3).length < (envelopeL toyS toyAs 3).length := by decide` — **2 < 3, a genuine ACTION comparison (queries asked vs envelope) in a declared step model**.
- Scope, verbatim (:69–72): "THE HONEST SCOPE: the flattening is an identity of OUTPUTS, not of costs … That is the price the lemma names, and it is bounded by the path count times the per-path bound." Flattening holds for **every** oracle (:653) — there is **no ¬Q witness** here to host a violation. The finder `toyS` is not the ¬Q witness's `uniLearner` (which is "argmin by direct comparison, not a fuel/step recursion", Extrap. :63).

### 3.2 `lean/TwoCurrencies.lean` — TOY (currency grammar + a genuine action budget comparison — on another object)

- **:73** `abbrev Cost : Type := Nat × Nat`; **:76** `def bits`; **:79** `def actions`; **:83** `def costAdd (c d : Cost) : Cost := (c.1 + d.1, c.2 + d.2)` (per-coordinate, never a scalar sum).
- **:124** `def costLe` (Pareto); **:217** `manyBits = (2,0)`; **:220** `manyActions = (0,1)`; **:223** `incomparable_pair`; **:234** `def FaithfulBoth`; **:242** `faithful_eliminates_incomparable`; **:251** `theorem no_faithful_scalarization (s : Cost → Nat) : ¬ FaithfulBoth s`; **:279** `costLe_partialOrder`; **:289** `not_total`.
- Action comparison: **:311** `def scanSteps : List Bool → Nat` (a real recursion); **:316** `scanSteps_target = 8`; **:344** `def feasible (c : Cost) := decide (c.2 ≤ stepBudget)`; **:347** `scan_infeasible : feasible costScan = false` (8 actions > stepBudget 4); **:353** `sum_prefers_scan`; **:359** `sum_gets_it_wrong`. This is an **independent action-currency comparison with a budget and a real step recursion** — but on the "find the first `true`" toy, with **no Q predicate and no ¬Q witness**.
- Scope (:49–55, verbatim): bit counts are "STIPULATED description lengths … the action counts of the scan are computed by an actual recursion"; the lesson "is proved only at the finite scale below."

### 3.3 `lean/ExtrapolationToy.lean` — TOY (the ¬Q witness; error currency)

- **:52** `def trueErr (c) (j) : Nat := (List.finRange 7).countP (fun x => decide (M j x ≠ c x))` — **a Bool-mismatch count, not an action count** (scope :52–53).
- **:56** `def empErr`; **:63** `def uniLearner … : Fin 4` — the named learner, "argmin by direct comparison, not a fuel/step recursion" (:61–63); **:73** `def witnessS : Fin 7 → Bool := fun x => decide (x.val = 6)` — the x=6-only subsample.
- **:83** `opt_lower : ∀ j, 2 ≤ trueErr toyTarget j`; **:85** `opt_attained : trueErr toyTarget 1 = 2`; **:87** `full_sample_exact … = 2`; **:93** `theorem partial_slack_real : trueErr toyTarget (uniLearner toyTarget witnessS) = 4` — **the ¬Q witness: error 4 > optimum 2**. There is no `act` recursion and no action bound in this file.

### 3.4 `lean/ComposedInstrumentToy.lean` — TOY (hosts the ¬Q witness + verifier; defines no action price)

- **:84** `@[reducible] def Q (S : Fin 7 → Bool) : Prop := trueErr toyTarget (uniLearner toyTarget S) ≤ 2`; **:93** `qUniversal : ∀ i : Fin 8, Q (honestMask i)`; **:101** `def violatingObject : Fin 7 → Bool := witnessS`; **:105** `qViolatedConcretely`; **:111** `theorem qViolated : ¬ Q violatingObject` (via `ExtrapolationToy.partial_slack_real`); **:122** `witnessOutsideClass : ∀ i, violatingObject ≠ honestMask i`.
- **:133** `verifierCheckUniversal (p) (i) := p i` (application only); **:140** `verifierCheckViolation : ¬ Q violatingObject`; **:153** `composedInstrument`. The witness's comparison is `¬ Q` — **error 4 > 2**, not an action count. No `act`/`B` price is defined here (G3, §5).

### 3.5 `lean/InstrumentSchemaToy.lean` — TOY-SCHEMA (the strongest co-location attempt: action recursion + count + bound on the SAME witness)

- **:76** `domainSize n := n + 2`; **:91** `def countSteps : Nat → Nat | 0 => 0 | k+1 => countSteps k + 1` — the step-count recursion; **:117** `def countDisagree (P) : Nat → Nat | 0 => 0 | k+1 => countDisagree P k + (match P k with | true => 0 | false => 1)` — counts false/mismatch outcomes; **:95** `actionsLearner n = 1`; **:97** `actionsErr n := countSteps (domainSize n)`; **:104** `actionsViolation n := actionsLearner n + actionsErr n`; **:109** `actions n := actionsUniversal n + actionsViolation n`.
- **:125** `def learner n M := match M 0 with | true => allTrueMachine | false => allFalseMachine`; **:130** `Qn n M := err n (learner n M) ≤ optimum n`; **:135** `honestMask n i`; **:138** `violatorMask n := fun j => decide (j = n+1)` — **the ¬Q witness**.
- Exact counts: **:155** `countSteps_eq : ∀ k, countSteps k = k`; **:163** `err_allTrue`; **:167** `err_allFalse : err n allFalseMachine = n+2`; **:200** `err_learner_violator : ∀ n, err n (learner n (violatorMask n)) = n + 2`; **:207** `gap_exact : ∀ n i, err n (learner n (violatorMask n)) = optimum n + (n+2) ∧ err n (learner n (honestMask n i)) = optimum n ∧ … = n+2`.
- Exact bound functions: **:249** `theorem actionsErr_formula : ∀ n, actionsErr n = n + 2`; **:253** `theorem actions_formula : ∀ n, actions n = 2 * n + 4`; **:242** `bits_formula : ∀ n, bits n = (n+3)*(n+2)`.
- Comparison: **:277** `def verifierViolationCheck (n) : Bool := decide (optimum n < err n (learner n (violatorMask n)))` — compare `optimum n = 0` (:171) against `err = n+2`: **an ERROR comparison**; **:280** `verifierViolationCheck_true : ∀ n, … = true`.
- Header, verbatim (:49–55): "one point test per domain point for the error count (`actionsErr n = countSteps (domainSize n) = n + 2`, `countSteps` recursing in lockstep with `countDisagree`); … (declared encoding, per-coordinate, NEVER summed together)". Bit counts stipulated; actions book the error-counting loop.

---

## 4. PRESENTATION ATTEMPT — cell-by-cell currency test

**Candidate named (before scoring), `CP1-cand-1`:** host the ¬Q witness `w = violatorMask n` / `witnessS`; finder `A := learner n` / `uniLearner`; step model = `countDisagree`/`countSteps`; `act(A,w) := actionsViolation n = actionsLearner n + actionsErr n`; exact-count `actionsErr_formula`; bound `B(n) := actions n = 2n+4`; comparison `act(A,w) ⋛ B(n)`. This is the strongest presentable combination because it is the **only** banked file where an action-count recursion, an exact-count theorem and an exact bound sit in the same file as the ¬Q witness.

| Cell (GQ-5 §9 / CP-1 :2614) | Concrete receipt for `CP1-cand-1` | Currency of the quantity | Co-located with the ¬Q witness? |
|---|---|---|---|
| (i) `act` recursion for a named finder | `learner` :125 + `countSteps` :91 / `countDisagree` :117; `actionsErr n = countSteps (domainSize n)` :97 | **actions** (declared step count, real recursion — but it counts the *error-counting loop*) | **Yes at TOY-SCHEMA**: the loop runs on `learner n (violatorMask n)` (:200). Alternative host `runFrom` :100 is actions but on `toyS`, not `uniLearner` (§3.1). |
| (ii) exact-count theorem | `actionsErr_formula` :249 (=n+2); `err_learner_violator` :200 (=n+2); at Fin-8 `partial_slack_real` :93 (=4) | **actions** for :249; **error** for :200/:93 (numerically equal here only because every masked point is a mismatch) | Yes for :249/:200; the witness-marking value at Fin-8 (:93) is error. |
| (iii) exact bound `B(·)` | `actions_formula : ∀ n, actions n = 2n+4` :253; Flattening `B(P,n)=P×(n+1)` :456 | **actions** (exact function of n), bits separate (:242) | Yes for :253 (whole-schema cost); Flattening's bound is on the flattening envelope, wrong object. |
| (iv) comparison receipt `act(A,w) ⋛ B(n)`, **independently in actions** | **None banked.** Nearest: `verifierViolationCheck = decide (optimum n < err …)` :277/:280 (0 < n+2); `toy_overhead` 2<3 :660 (actions, wrong object); `scan_infeasible` 8>4 :347 (actions, wrong object, no Q) | **error** in the only co-located receipt (:277); **actions** only on other objects (:660, :347) | **NO — this is the obstruction.** The one comparison on `w` is error; the only action comparisons are on objects with no ¬Q witness. |

### 4.1 The comparison cell is the crux — independent action derivation attempted and refused

The pre-registered test (§1.1 item 5) is now run.

**Attempt 1 — `countSteps` as an independent action count of the finder on `w`.** `countSteps` is a genuine step recursion (:91, :155 `countSteps_eq : ∀ k, countSteps k = k`) and `actionsErr n = countSteps (domainSize n) = n+2` (:97/:249) is a banked action count on `w` — cells (i)–(iii) look matched. But the discriminating test fails: `countSteps (domainSize n)` scans `n+2` points for **every** mask. For an honest member `err n (learner n (honestMask n i)) = 0` (:195–198) while `countSteps` is still `n+2`; for the violator `err = n+2` (:200). The action count is **witness-invariant**; the only quantity that changes is the `countDisagree` outcome. `gap_exact` (:207–214) records exactly this: the `n+2` gap is a gap in **error**, with the action count identical. A comparison built on `countSteps` therefore holds equally for Q-holders and the ¬Q witness and cannot mark `w` as ¬Q. Making it mark `w` requires reading the *mismatch count* `err = n+2` — which is cell (iv) as error, i.e. the SG-1 trap.

**Attempt 2 — "the mismatch count is itself a count of point-reading actions."** At Fin-8, `trueErr = (List.finRange 7).countP (fun x => decide (M j x ≠ c x))` (:52–53) performs 7 point evaluations for **any** mask; the value `4` is the number of *mismatch outcomes*, not the number of actions. Re-describing `4` as "4 actions" is a category error — the file's own scope (:52–53) says it is "a **true error** (a Bool-mismatch count), not an action count", and GL-1 row 33/Fig 12 :125–130 forbid re-pricing it. The numerical coincidence `err(violator) = n+2 = countSteps(n+2)` holds **only** because every masked point of the violator is a mismatch; it is a stipulated coincidence of this one object, not a matched general definition. Relabeled-error → refused (SG-1 trap).

**Attempt 3 — stipulate a wrongness weight/density so finding-out the violation costs more actions.** E.g. declare `act(A,w) = err(A,w) + T` with `T ≥ 1` and call the excess "extra actions paid for being wrong". This is exactly SA-1's F3-by-stipulation kill (`Action ≥ T+1` true because `λ ≥ 1`; `room_sa1_structural_action.md` Run 1812 registration :2602) and CP-1 SHADOW :2618. Refused.

**Attempt 4 — import a non-scalar error→action conversion.** Would need a bank-named universal conversion rate with a proof preserving both orders unsummed and a witness application; CV-1 closed `NOT SEARCHED-with-reason` with the universal form OPEN and four borders unmet, and any single scalar is killed by `no_faithful_scalarization` (§1.1 item 6). No such receipt is banked; importing one is a mint, not a presentation. Refused (CV-1 conversion gap).

**Comparison-cell verdict:** no independent action-currency derivation of `act(A,w) ⋛ B(n)` exists in the banked receipts. The comparison that marks `w` as ¬Q is error; the comparisons that are actions do not touch a ¬Q witness.

### 4.2 Currency audit across the whole bank

- **Actions with a step model, no ¬Q witness:** Flattening `toy_overhead` 2<3 (:660; `toy_all_oracles` :653), TwoCurrencies `scan_infeasible` 8>4 (:347; `scanSteps_target` :316).
- **¬Q witness, error currency:** ExtrapolationToy `partial_slack_real` 4>2 (:93), ComposedInstrumentToy `qViolated` (:111), InstrumentSchemaToy `verifierViolationCheck` (:277).
- **Action counts co-located with the witness but witness-invariant and not a comparison marking ¬Q:** InstrumentSchemaToy `actionsErr_formula`/`actions_formula` (:249/:253).
- There is no row in which all four properties hold at once. Fig 14 :61–88: the action reading and the error reading are two projections of one toy web; the witness is visible in one projection only.

---

## 5. G3 FIRST — instrument price or witness-matched signature field?

The FIFTH-FAILURE line (:2616) and G3 are applied first.

**Finding: `CP1-cand-1`'s action numbers are the instrument's own declared price, not a candidate-checkable field on the witness.**

- `actions n = 2n+4` (:253) and `actionsErr n = n+2` (:249) price the **whole-schema check** (universal application + one violator learner run + one error count), exactly as the header says (:44–55: "one whole-schema check … Actions are never summed with bits"). They are `InstrumentSchemaToy`'s declared encoding cost — the instrument's price.
- Flattening's `|envelopeL| ≤ P×(n+1)` (:456) prices the flattening schedule's own query count; the file says "identity of OUTPUTS, not of costs" (:69–70) and flattening holds for every oracle (:653), so there is no violated Q to host a witness.
- TwoCurrencies' `(2,0)/(0,1)`, `no_faithful_scalarization` (:217/:220/:251) are the currency monoid/negative theorem, with no `act(A,w)` and no ¬Q witness.
- `ComposedInstrumentToy` (the registration's named comparandum, :2616) composes the universal object, Q, the violation and the verifier (:153) and defines **no action price at all**; it is the *host* of the witness, not a priced candidate field. Calling the composed object's quantities a "pair price" would itself be a mis-reading.

Because the only banked action figures are instrument prices, and the only witness-marking comparison is error, the G3 horn is the **instrument-price horn** (SG-1 :2608's fifth-failure): "the candidate is a relabeling of the instrument price with no finder/recursion/B/receipt attachment to a ¬Q witness". G3 verdict: **FAIL (instrument price ≠ candidate signature field)** — B with G3 reason, independently of the §4 currency failure.

One-pool check (Fig 2 :40): these receipts are cited together because they are one corridor evidence pool stating the two-currency grammar, not because five independent receipts corroborate a presented candidate; their agreement cannot upgrade a declared price into a witness field (Rule 10 scoped).

---

## 6. STAMP

**STAMP (plain): STAMP B — `CO-LOCATION-IMPOSSIBLE-AT-TOY`.**

**The specific obstruction, named:** **`currency mismatch of the comparison cell`** — with derivative **`CV-1 conversion gap`** and **`SA-1 F3-by-stipulation`**. Even in the one TOY-SCHEMA file where the act recursion (`countSteps` :91, `actionsErr n = countSteps (domainSize n)` :97/:249), the exact count (`err_learner_violator` :200) and the exact bound (`actions n = 2n+4` :253) co-locate with the ¬Q witness (`violatorMask n` :138), the action count is witness-**invariant** (honest and violator both scan `n+2` points, `gap_exact` :207–214), and the comparison that marks the witness as ¬Q is the **error outcome** (`verifierViolationCheck = decide (optimum n < err …)` :277–285; at Fin-8 `partial_slack_real` 4>2 :93). The only banked **action** comparisons (`toy_overhead` 2<3 :660; `scan_infeasible` 8>4 :347) live on objects with no ¬Q witness and cannot be carried onto this witness by shape-similarity (Fig 6 :21; Fig 14 :61–88). No derivation makes the comparison an action count independently; every route to one is a refused reading below.

**G3 reason (fifth-failure, :2616):** the candidate's action figures are the instrument's declared price (`actions n = 2n+4`; Flattening's envelope bound; TwoCurrencies' monoid), not a witness-matched signature field — instrument price ≠ candidate signature field.

**Why each rescue is refused (explicit):**
- **Relabeling the error as actions** → SG-1 trap; `trueErr` is a Bool-mismatch count (`ExtrapolationToy` :52–53), Fig 12 :125–130, GL-1 row 33.
- **Stipulating a density / wrongness weight** → F3-by-stipulation (SA-1 Run 1812; CP-1 SHADOW :2618); "Action ≥ T+1 true because λ ≥ 1" is NOT a derivation.
- **Scalarizing error + actions into one price** → killed faithful-scalarization (`no_faithful_scalarization` :251–255 via `(2,0)/(0,1)`), Fig 12 :130, GQ-10.
- **Importing a universal conversion rate** → CV-1 OUTCOME B, universal form OPEN, four borders (BGS/RR94/Mahaney/Ladner) unmet (CV-1 §8.4); a mint, not a presentation.
- **Composing banked receipts to manufacture the missing bond** → Fig 6 :21, "MINT composes inside the closure and can never add an atom"; Fig 12 :5–8, the bond is the unpaid half.
- **Incompatible definitions** → Flattening's finder is `toyS` (an `Adaptive` strategy), the witness's finder is `uniLearner` (argmin-by-comparison, :61–63); no banked `act` recursion for `uniLearner` exists, so even cells (i)–(iii) cannot be matched across those files without a new build.

**Explicit refusals (SHADOW :2618):**
1. **No stipulated comparison.** A comparison true by defining a density/weight is F3 (SA-1); none is issued.
2. **No relabeled error count.** ExtrapolationToy's `4 > 2` and InstrumentSchemaToy's `0 < n+2` are error comparisons; they are NOT credited as the action field (SG-1 trap).
3. **TOY only; no general claim.** Even a positive would be SUPPLIED-AT-TOY-GRADE; slot (ii) stays OWED; no violator is exhibited at general grade.
4. **No circuit bound / route ceiling.** No lower bound against any circuit class attempted or banked.
5. **No build, no detector.** No candidate is presented (outcome B); the GQ-5 gate (:165) is NOT fired. Even on outcome A the kernel build would be a SEPARATE later room, not this one.
6. **Analogy ≠ receipt; one pool.** Shape-similarity between Flattening/scan action counts and the witness's error count confers no matched receipt (Fig 2 :40).
7. **NOT FOUND ≠ ABSENT.** The obstruction is scoped to opened banked TOY receipts; a future receipt may supply the field (Fig 8 :39).

---

## 7. SIX-QUESTION AUDIT (Common Rule 7, room-scoped)

1. **Start.** From CP-1 :2614–2619 (present a co-located axis-2 candidate, four cells on one ¬Q witness, matched in actions) → residual moved from "can the four cells be presented together?" to "the strongest co-located candidate still marks ¬Q only in error; the action count is witness-invariant; STAMP B with currency-mismatch / CV-1 / SA-1 obstruction." No general claim.
2. **Traction.** Tether quoted verbatim before verdicts (§2: Fig 9 :60, Fig 12 :125–130/:5–8, Fig 2 :40, Fig 8 :39, Fig 6 :21, Fig 14 :61–88); gates + pre-registration quoted verbatim before search (§1); candidate `CP1-cand-1` named before scoring (§4); five Lean files read in place and quoted with exact def/theorem names + line numbers (§3, all TOY/TOY-SCHEMA); G3 applied first (§5). Refused terms and what refused them: "`err = n+2` is an action count" (witness-invariance + `ExtrapolationToy` :52–53 + Fig 12 :125–130); "mismatch scan = finding-out actions" (category error, countP counts outcomes); "`err+λ` is an action derivation" (SA-1 F3); "error→action scalar" (TwoCurrencies :251 + Fig 12 :130); "import a rate" (CV-1 B); "`toy_overhead` transfers to the witness" (object mismatch, Fig 6 :21); "four cells present ⇒ A" (matched-action-comparison clause :2614, §4.1).
3. **Open.** A witness-matched action comparison that distinguishes Q-holders from the ¬Q witness (the missing cell; GQ-5 §9 :163); a non-scalar error→action conversion with a general form and four-border compliance (CV-1); the general-grade axis-2 form (rows 14/15 SPEC-ONLY, untouched); axis 3 (independent, not closed here); the GQ-5 detector gate (:165), unfired until a candidate presents all four fields.
4. **Aggregate (unbundled).** Action comparisons with a step model but no ¬Q witness: 2 (`toy_overhead` 2<3; `scan_infeasible` 8>4). ¬Q witnesses marked by error: 3 (`partial_slack_real` 4>2; `qViolated`; `verifierViolationCheck`). Action recursions co-located with the witness but witness-invariant: 1 (`countSteps`/`actionsErr_formula`). Rows in which all four co-locate with an action comparison: 0. Counts are filter denominators under Fig 9 :60, never a presentation verdict. Per object, never averaged (Fig 2 :40).
5. **Statuses.** MUST-REMAIN-TRUE — Fig quotes §2; Rule 10 scoped both clauses; Rule 11 gates; axis-named grades; GQ-5 distinction (instrument price ≠ signature field); spec/price ≠ detection; toy ≠ general; scalarization ban; SHADOW refusals. POSSIBLY TRUE — a future TOY receipt supplies a witness-matched action comparison (nothing here excludes it; scoped NOT FOUND only, Fig 8 :39). EXCLUDED — any banked co-located action comparison on this witness; any detector build this room; any general-grade stamp; any scalarized or stipulated comparison.
6. **Rooms.** None opened by this pass. NEXT PIECE (§9) is the only pull.

---

## 8. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure?** Refused: CP-1 is distinct from SG-1 (which censused cells on four objects and named the gap; this room attempts the presentation and finds a sharper obstruction — witness-invariance of the action count), from GQ-5 (specification), from CV-1 (conversion relation, not a candidate field), from SA-1 (stipulated action structure), and from a GQ-3 build. The new object is the co-location attempt with a currency audit and a named obstruction, not any of those.
2. **Anchor read too narrowly?** Refused: anchors kept apart — registration gates (:2614–2619), GQ-5 spec (:123/:129/:163/:165), figure law (§2), Lean file bodies (§3: Flattening :69–70/:653, ExtrapolationToy :52–53/:61–63, TwoCurrencies :49–55, InstrumentSchemaToy :44–55/:207–214), CV-1 §8.4 borders, SA-1 F3. Axis-2's anchor is the file bodies' witness-invariance of `countSteps`, not a "finding-out must cost something" intuition.
3. **Inert vocabulary?** Refused: deleting `CO-LOCATION-IMPOSSIBLE-AT-TOY` would merge the missing witness-matched action comparison with banked instrument prices and license a detector build against a field nobody has stated; deleting "independently derived in action currency" would let an error count or a stipulated density through as the comparison; deleting the TOY grade would merge a finite obstruction into a general claim.
4. **Descriptive pricing?** Refused as verdict-pricing: no bits/actions total is summed; quoted prices (`P×(n+1)`, `2n+4`, `n+2`, `2<3`, `4>2`, `8>4`, `(2,0)/(0,1)`) are per-object in their own currencies at their own grades; the cell counts in §7.4 are a census denominator (source §4), never a price.
5. **Repetition as traction?** Refused: one presentation pass on one gap; each Lean receipt cited once with scope and object (§3); no toy rebuilt, no kernel run, no search, no external source opened. The single new outputs are the named candidate `CP1-cand-1` (§4), the witness-invariance argument (§4.1) and the named obstruction (§6); SG-1's "different objects" finding is not re-derived as novelty — it is sharpened, not repeated.

---

## 9. NEXT PIECE

Because the stamp is B, the owed piece is a **mint, not a build in this room**, and co-location needs a genuinely new receipt:

- **Witness-matched action comparison (the missing cell).** A separate **TOY / TOY-SCHEMA** row that defines, for the row-39 learner host (`uniLearner`/`learner`), an `act` recursion in a declared step model whose value **differs** between Q-holders and the ¬Q witness — e.g. a finding-out budget the violator exceeds and honest members do not — together with `act(A,w) = v`, an exact `B(n)` in actions, and the comparison `act(A,w) ⋛ B(n)`. The discriminating condition is the one this room applied (§1.1 item 5): the action quantity must not be witness-invariant. Bits declared separately, never summed (Fig 12 :125–130; TwoCurrencies 1493). This is GQ-5 §9 :163's owed mint, now with the extra witness-discrimination requirement CP-1 revealed. Mint, not search; upgrades nothing at general grade.
- **Non-scalar conversion, if the comparison is to be imported rather than minted.** A bank-named non-scalar error→action relation with a general-form statement, an order-preservation proof that does not sum, and a witness application — exactly CV-1's missing items 1–3 (§10.2), plus four-border compliance. None exists in the bank; any scalar instance is killed (TwoCurrencies :251).
- **GQ-5 gate (unfired).** A detector is registerable only when a single presented candidate carries all four signature fields (§9 :165). No candidate was presented (B); no build, no search (Fig 8 :39). If a future room stamps A, the kernel build is still a **separate later room**, never this one.
- **Axis 3** (record-boundary cost, GQ-5 §6 :124/:131) is independent and not closed by this pass; supplying axis 2 does not supply it, and currencies are never summed.

---

## 10. CLOSE

P VS NP: OPEN. NO CLAIM ANYWHERE. STAMP: **B — `CO-LOCATION-IMPOSSIBLE-AT-TOY`**; specific obstruction: **currency mismatch of the comparison cell** (action count witness-invariant; witness-marking comparison is error), with **CV-1 conversion gap** and **SA-1 F3-by-stipulation** as the two rescues that fail; **G3 reason: instrument price ≠ candidate signature field**. NO GENERAL VIOLATOR EXHIBITED, SUPPLIED, OR DETECTED. NO CANDIDATE PRESENTED; GQ-5 DETECTOR-BUILD GATE NOT FIRED. TOY FORM ≠ GENERAL SUPPLY. SPECIFICATION/PRICE ≠ DETECTION. SCALARIZATION FORBIDDEN (RUN 1493). STIPULATED COMPARISON = F3 (SA-1). RELABELED ERROR = SG-1 TRAP. ANALOGY ≠ RECEIPT; ONE EVIDENCE POOL (FIG 2 :40). MINT COMPOSES INSIDE THE CLOSURE, NEVER ADDS AN ATOM (FIG 6 :21). NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). TWO GRADES NEVER MERGED. NOT FOUND / NOT SEARCHED NEVER ABSENT (FIG 8 :39). THE KERNEL IS THE ARBITER (NOT INVOKED — DOCUMENT-ONLY).
