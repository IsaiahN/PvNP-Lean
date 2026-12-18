# ROOM BO — typed gap analysis: the atom as a Lean structure with missing fields

- DECIDES: WATSON document pass banked on the user's request to preserve the 'cleaned core' typed specification of the audit atom and the field-by-field gap analysis it enables. Content: (1) a Lean structure sketch separating Q : PPT → Prop (universal property on algorithms) from Q' : Arena.Carrier → Prop (checkable property in the arena), with fields carrier/wf/capture/bond/descent/check/exhibit - the load-bearing field being bond : ∀ A, Q'(capture A) → Q A (the preservation law / S→W bond / Run 1515 validity-only transfer), and descent : ∀ a, Q' a → ∃ b, Q' b ∧ b ≺ a (the no-infinite-regress contradiction engine); (2) the field-by-field mapping of every closed room to the specific field it lacked; (3) the mechanical location of Rice's obstruction: decidable Q' + bond over all programs ⇒ decidable Q, contradiction - so the denominator mismatch sits exactly in the bond field; (4) honest corrections vs the raw sketch. HONEST CEILING: this is a SPEC / import filter, NOT a receipt - no kernel build, no atom filled, no claim.
- HOURS: one document pass; figure lines quoted verbatim BEFORE verdicts; no new search.
- PRIOR CASE: Run 1588 BM [invariant sets this spec operationalizes], Run 1589 BN [Rice obstruction located in the bond field], Runs 1570-1572 [AW/AX/AY], Run 1573 AZ, Run 1579 BF, Runs 1502/1504 E/H [schema/generating checker], Run 1494 [eight slots], Fig 9 :60, Fig 12 :117, Fig 10 :42, Fig 6 :21.
- ANALOGUE: a parts list with empty slots - each banked negative is identified by the component it failed to supply [actors / currency / anchor = the structure field / the candidate / the unfilled slot (ii)].
- LIMIT: no P!=NP claim, no circuit lower bound (route ceiling), no collapse proof, two grades never merged; the structure is a hypothesis-shaped specification, NOT an existence assertion; no kernel build.
- Closure searched: the atom's typed shape and which field each closed room lacked.
- Atom hoped for: a banked import filter (field-by-field near-miss test), NOT a receipt.
- Status: BANKED at Run 1590 by the main session.

---

## 1. TETHER — verbatim, BEFORE any verdict

- **Fig 5 :65** — "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a…" → the structure is the ordinary term; writing it down is the point, not a route.
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → the structure can price which field is missing; it cannot manufacture the field.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." → the `bond` field is decisive; same carrier/capture atoms with a different bond is a different object.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → this structure is a filter; passing all fields still requires a kernel receipt.
- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it." → the `check` field must verify the universal proof without authoring it.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → a field-by-field miss map is NOT FOUND, never ABSENT.

**Strain tests.** Fig 6 :21 governs mintability, not "structures are useless" — refused. Fig 8 :39 governs verdict status, not "missing fields are proved impossible" — refused. Fig 9 :60 governs filter-vs-verdict — the structure is explicitly a filter, no strain. Fig 12 :117 governs bond-vs-atoms — used to locate the missing field, not to merge cases.

---

## 2. THE STRUCTURE (corrected sketch)

Two properties, two types — the raw sketch conflated them:

```lean
(Q  : PPT → Prop)            -- universal property on algorithms        (slot ii)
(Q' : Arena.Carrier → Prop)  -- checkable property in the arena         (arena-side)

structure Container where
  carrier   : Type
  wf        : WellFounded (· ≺ ·)                    -- no infinite regress
  capture   : PPT → carrier                           -- coverage: every A lands
  bond      : ∀ A, Q' (capture A) → Q A               -- LOAD-BEARING (Run 1515, validity-only)
  descent   : ∀ a, ¬ Q' a → ∃ b, ¬ Q' b ∧ b ≺ a       -- CORRECTED: violation-side (else contradicts wf)
  check     : ∀ (p : ProofOf (∀ A, Q A)), Verify p = true  -- universal level, cheap (priced in `actions`)
exhibit : ∃ f, ¬ Q f                                   -- slot iii
```

**Corrections vs the raw sketch** (why the original would not compile or mis-specified):
- `Exhaustible` is not a Mathlib class — use `Fintype`/`Finite` or a custom decidable-descent predicate.
- Big-O is `=O[l]` over a filter, not `= O(1)`; the raw `n` was out of scope. Cost is priced via the TwoCurrencies `Cost := Nat × Nat`, not a scalar.
- `containment` was a proof of a ∀, not a function — `containment f` was ill-typed; use `capture f`.
- Slot (viii) is at the level of **the universal proof**, not per-element `Q a` — `check` verifies `proofOf (∀A, Q(A))` without authoring it (the `ComposedInstrumentToy` shape).

**Where the load-bearing obligation sits:** `bond`, then `descent`. `capture` alone (every A lands) is bounded space (S), which the corridor has at TOY grade; it proves nothing about Q without the preservation law. `bond` and `descent` are fields no object holds at general grade.

---

## 3. RECOGNIZERS — turning the map into a pre-loop test

Each field gets a recognizer and a kill criterion, so a candidate can be triaged before a WATSON loop is spent. This is the upgrade that makes the spec a usable instrument.

| Field | Recognizer (what would settle it) | Killed by (banked row) |
|---|---|---|
| `capture` | size-respecting law: small A ⇒ small handle, bounded arena at general grade | ANF rank refutation; whole-space envelope (AW 1570, AX 1571) |
| `bond` | soundness of capture w.r.t. Q **and** ∀-discharge over all PPT; validity-only one-way | finite denominator; Rice (AZ 1573, BF 1579, BN 1589) |
| `descent` | well-founded ≺ with a strict-decrease map on ¬Q′ objects | computable form killed (BP 1591: halting/Rice); **proof-valued form NOT FOUND** (no structural kill, symmetric with `bond`) |
| `check` | cheap check of THE UNIVERSAL PROOF, non-producing | schema (Room E 1502); generating checker (Room H 1504) |
| `exhibit` | explicit f with ¬Q(f), cheap violation | premise-equivalent bridges (BE 1578) |
| `price` | bits + actions, unsummed, at general grade | neither currency lifts (BB 1575); generic-model-only (BJ 1586) |

**Use:** a candidate failing any recognizer is triaged out before a loop — five-attribute filter logic, now typed per field. Passing all recognizers is necessary, not sufficient: the kernel still checks the receipt (Fig 9 :60).

---

## 4. CORRECTNESS FIXES TO THE FILTER (so it does not wrongly exclude)

1. **Scope Rice precisely.** Rice 1953 blocks a *decision-procedure* bond: decidable Q′ + undecidable Q ⇒ bond cannot be total-computable. But slot (ii) requires Q **proved** universal, not decidable. A *proof-valued* bond is not excluded by Rice. The filter must not kill proof-based bonds on Rice grounds alone.
2. **Bind the carrier and Q′.** `Arena.Carrier` is abstract, so no candidate can concretely fail. Candidate carrier types already in the ledger: truth-table compressions, decision trees, circuit descriptions, proof objects — each supplies different fields. A filter with an abstract carrier cannot fail any candidate; binding it gives the test teeth.
3. **Per-field price tags.** Annotate each field with its currency cost (bits for the capture description, actions for the check) using the TwoCurrencies grammar; BB showed neither lifts at general grade, so "not TOY" must be checked field by field.

---

## 5. THE FIELD NO ROOM HUNTED: `descent`

Every prior room hunted `capture` (a handle / arena / bounded space), `check`, `exhibit`, `price`, or `bond`. **No room was chartered to hunt the `descent` field** — a well-founded strict-decrease map on a counterexample, the engine that makes order-10 / four-color / Fermat work (SET A invariant 5). Distinct from AW/AX (bounded arena, not decreasing transformation) and from AM 1560 (the arithmetic dimension inequality is a finite count, not a descent map). It will likely meet the same "no measure on PPT" wall — but that is a hypothesis to test once, not an assumption. Named here as the forward-motion target; opened as a separate room only if requested.

---

## 6. SIX-QUESTION AUDIT

1. **Where did you start, how far?** Started from the user's spec request; now an ordinary term with a corrected structure, recognizers, correctness fixes, and a named untried field. **Narrowed** — the gap is field-typed.
2. **Traction:** Fig-quoted before verdicts; corrected Q/Q′ split; four compile/spec corrections; six recognizers with kill rows; three correctness fixes; the descent field identified as untested.
3. **Still open:** general-grade `bond` and `descent`; no source supplies them; Rice blocks the decidable-bond form only.
4. **Aggregate (unbundled):** capture≠bond; bond≠descent; decidable-Q′≠proved-Q; abstract-carrier≠usable-filter; scalar-price≠two-currency; finite-∀≠general-∀; schema≠one-proof; generating-verifier≠non-producing.
5. **Statuses:** *must remain true* — route ceiling, two grades, banked kill rows, Rice's actual scope; *possibly true* — a general-grade bond/descent exists but is not opened; *excluded* — decidable-bond criterion for all PPT (Rice), scalarized price.
6. **Which is a room?** **The descent field** — no room chartered it, neither forced nor excluded, distinct closure. Named; not opened here.

## 7. FIVE-FAILURES CHECK

1. **Rename a closure?** No — organizes banked findings into a typed filter; no loop re-run.
2. **Anchor read too narrowly?** Figures quoted verbatim; claims cited from opened sources.
3. **Inert vocabulary?** Every field names the room that failed it; corrections remove non-compiling terms.
4. **Pricing descriptive?** No prices claimed — structural constraints, filters not receipts.
5. **Repetition as traction?** TOY-vacancy proof explicitly demoted to low-value bookkeeping, not counted as reach.

## 8. NEXT PIECE

The structure is a filter, not a receipt (Fig 9 :60). Forward motion = the untried `descent` field. The cheapest checkable move = a TOY-grade vacancy receipt showing the banked TOY receipts fill their fields but fail `bond`'s general ∀ — bookkeeping, stamped TOY, not reach.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED. THE KERNEL IS THE ARBITER.

## 9. CORRECTION (this beat, after BP 1591) — field types fixed

Three type errors in the §2 structure were caught by a review after BP 1591 and fixed byte-level; the bottom line (filter, not receipt; atom OWED) is unchanged:
- **`descent`** was written on `Q' a` (the good property) — combined with `wf` that is an infinite descent whenever Q' is inhabited, making the structure uninhabited. Corrected to the **violation side** (`¬ Q' a`), which is the actual contradiction engine and matches the §3 recognizer ("strict-decrease map on ¬Q' objects"). This was the error that mattered.
- **`check`** was written per-element (`Verify (proofOf (Q' a))`), contradicting the artifact's own correction note (slot (viii) is at the level of the universal proof). Corrected to `Verify (proofOf (∀ A, Q A))`; cheapness is priced in the `actions` coordinate, not in the `check` proposition.
- **Recognizer status for `descent`** over-compressed BP 1591: the kill applies to the *computable* measure (halting/Rice); the **proof-valued** form is NOT FOUND in opened sources, not structurally excluded — now stated symmetric with `bond`.

Two further issues were in the chat elaboration only, not in this banked file, and are therefore not applied here: an ill-typed `no_author : ¬ (∃ f, ⊤ → ProofOf …)` (vacuous-or-false; non-production is audited from code, not typed as a proposition) and undefined `BehaviorOn/Restrict/⊒` in a `capture_sound` field (the `bond` field already carries soundness). The phrase "complete map" is retained only in the Fig 9 :60 sense (filter for the budget), never as a claim of exhaustion: every field has a tested negative **in opened sources**, and the proof-valued forms of `bond` and `descent` are NOT FOUND, never ABSENT.

