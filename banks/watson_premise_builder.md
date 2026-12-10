# WATSON PREMISE-BUILDER RULING — which premise first, and the builder's first artifact

(WATSON design pass, 2026-12-07, for the TERMINAL RUNG: the premise builder. Derived from
watson_apex_ruling.md's premise section, watson_terminal_ruling.md's rung list, the record's
premise census (lines 860-1034), PremiseTerms.lean's bound terms and certified correspondence
ledger, and CircuitSubstrate/CircuitSubstrateEmbed's landed vocabulary. No P=NP or P!=NP
claim is made anywhere. The premises are not discharged by fiat — the builder ADVANCES one,
and the advancement's honest form is named.)

---

## THE DECISIVE QUESTION — which premise first (unbundle before choosing)

The four Targets, per the record's own census (lines 860-867, 881-906) and the apex ruling's
binding (PremiseTerms.lean): (1) EF not p-bounded; (2) S1₂-provable (feasible) anticheckers;
(3) E-hardness (a concrete function in E hard for subexponential circuits — Pich-Santhanam
Condition I); (4) one-way functions (their variant list: "OWF from NP not subset P/poly +
hardness of E", line 866-867). Four items — four candidate toy artifacts — picked apart:

1. **EF not p-bounded** — a toy artifact would need a toy proof system formalized in Lean
   (proof objects, a proof checker, an enumeration of small proofs). NO proof system exists
   in the landed vocabulary; the toy-scale lower bound it would produce is the
   falsifier-probe class (the w=2-gate's cousin — the apex ruling already names that class
   parked with an instrument gap). HOURS: weeks at honest fidelity; the landing decides
   nothing about the Target proper (a toy Frege lower bound is a fragment datum, and the
   record's own discipline prices fragment data as FILTERS). NOT FIRST.
2. **S1₂-provable anticheckers** — the toy anticheckers ARE certified (the landed ledger:
   premise_antichecker_general_1/window_2/window_12). The premise's content beyond them is
   the GENERATOR's provability in a weak system — and the record states the S1₂/EF
   formalization is "not established" (line 998-999). Its toy form (the generator's
   totality) is exactly Move-3 obligation (i) — the apex rung's residual, already staged as
   Stratum1Step in ApexInstances.lean. NOT FIRST — it is the apex's continuation, not a new
   premise artifact (keep the order).
3. **E-hardness** — the record's own identification: Condition I is "given for free" in the
   case-split sense (line 1018-1021), and its toy artifact consumes LANDED theorems
   directly: the certified rungs ARE resistance data for a circuit class (the DNF
   instrument embedded in LCirc, l3dnf_embedding landed), and the premise's name is a SIZE
   statement — the only missing piece is the SIZE BOOKKEEPING that converts the certified
   rung data from DNF-term units into the circuit instrument's own size units. HOURS:
   hours-scale (two mechanical accounting lemmas + two instances over landed receipts).
   **FIRST.**
4. **One-way functions** — no toy object exists; the premise's shape is conditional-by-
   construction (OWF from NP⊄P/poly + hardness of E — it is DOWNSTREAM of the E-hardness
   artifact). NOT FIRST (keep the order).

**The decisive answer: E-hardness first.** The value-of-information move: its first lean run
consumes only landed theorems, its landing produces the premise's own units (circuit size vs
input size), and the alternative acts on failure (fix the accounting) differ from the acts on
success (extend the instance family along the certified windows) — A ≠ B, so the run carries
value.

## THE FIVE-LINE HEADER

- **DECIDES**: if the staged artifact lands → the E-hardness premise's toy artifact EXISTS:
  the Target proper's E-side and hardness-side both have kernel-certified instances in the
  circuit instrument's own units, and the next act is the mechanical scale-chain (extend the
  instances along the certified windows n=7/8/10/12) plus the fragment-honesty note. If the
  size accounting fails to land → the DNF-circuit size model is wrong somewhere → correct
  CircuitSubstrate's catalog BEFORE any further premise work spends. If both outcomes led to
  the same act, we would not run it — they do not.
- **HOURS**: two accounting inductions (upper/lower size bounds for embedded DNFs), two
  resistance instances over the landed receipts (receipt_rung5 at (8,5); no_correct_12_dnf
  at (10,12)), two E-side instances over the landed collapse receipts (receipt_collapse8 at
  n=8; receipt10 at n=10), one conjunction def. Everything mirrors landed proof shapes.
- **PRIOR CASE**: the correspondence ledger's three certified instances — general_1 (the
  canonical 3-point antichecker at every size), window_2 (A5 at n=8), window_12 (A12w at
  n=10) — are TERM-COUNT-pinned killings. The builder's artifact keeps their killing shape
  and re-expresses the instrument in the circuit's size units, which is the premise's own
  currency ("hard for SUBEXPONENTIAL CIRCUITS" — a size statement, Condition I, line 861-862).
- **ANALOGUE**: scan_universal_statement.html's binding discipline (the statement binds, the
  receipts decide); the falsifier-probe design's both-outcomes-banked table; the apex
  ruling's L3Resistance statement-shape — the builder's artifact is its first fragment-level
  instance.
- **LIMIT**: the toy ceiling, named precisely. The artifact's resistance instances are
  fragment-level (the DNF instrument ONLY — LCirc circuits outside the l3DNF image are not
  resisted by these instances; that is the w>2-gate's territory, parked). The E-side
  instances are window-level (n=8/10 truth-table computability — the toy's E, not E at
  scale). The landing does NOT discharge the premise; it converts certified data into the
  premise's own units and makes the full form's shape checkable.

## THE BUILDER'S FIRST ARTIFACT — exact theorem shape

File: `LeanReceipts/LeanReceipts/PremiseEHardToy.lean`. Three layers:

**(1) The size-accounting pair** (the premise's currency, made precise for the embedded DNF):
- `l3Size_litAt_le` : every literal-circuit has size ≤ 2 (cases l).
- `l3Size_termAt_le` : l3Size (l3TermAt t off) ≤ 3 * t.length + 1 (induction).
- `l3Size_l3DNF_le` : with all term lengths n, l3Size (l3DNF terms) ≤
  terms.length * (3*n+2) + 1 (induction).
- `l3Size_l3DNF_ge` : with all term lengths n, terms.length * (2*n+1) + 1 ≤
  l3Size (l3DNF terms) (induction; the lower side is what makes a size bound PIN a term
  count).
- `dnf_size_band` : the conjunction — the size window of a k-term length-n DNF-circuit.
  Worked numbers (the decide-cost map's constants, all computed here not in the kernel —
  kernel_lessons §1): at n=8 the band is [17k+1, 25k+1]; at n=10 it is [21k+1, 32k+1].

**(2) The hardness side in circuit-size units** (`HardSide n s b` — no certificate-size
bound: that is the UniformLadder apex's content, rung (a), not this premise's; conflating
them would be verdict overreach across rungs):
- `HardSide n s b := ∃ cert, (∀ a ∈ cert, a.length = n) ∧ (∀ terms, terms.length = s →
  (∀ t ∈ terms, t.length = n) → l3Size (l3DNF terms) ≤ b → ∃ a ∈ cert,
  l3Eval (l3DNF terms) a ≠ satOfBits a)`
- `hard_side_n8 : HardSide 8 5 131` — cert := Cert5 (10 points), via receipt_rung5 +
  l3dnf_embedding (landed). The size bound 131 = 5*(3*8+2)+1 is the upper accounting's
  ceiling: EVERY 5-term length-8 DNF-circuit has size ≤ 131 — the instance records the size
  window of the certified rung.
- `hard_side_n10 : HardSide 10 12 373` — cert := A12w (51 points), via
  no_correct_12_dnf + l3dnf_embedding. 373 = 12*(3*10+2)+1.

**(3) The E side + the premise-proper binding**:
- `ESide n := ∃ c C, l3Size C ≤ 2^(c*n) ∧ (∀ m < 2^n, l3Eval C (bitsOf n m) ==
  satOfBits (bitsOf n m))` — the toy's E-computability: SAT_n's truth table computed by an
  exponential-size circuit (the toy E; the scale E is the Target proper's open side).
- `e_side_n10 : ESide 10` — C := l3DNF dnf10Terms (the 13-term collapse circuit, landed as
  receipt10), size ≤ 417 = 13*(3*10+2)+1 ≤ 2^10, c := 1; plus `e_side_n8 : ESide 8` via
  receipt_collapse8 (dnf8nTerms, size ≤ 157 ≤ 2^8). The needed glue: `dnf10Terms`/
  `dnf8nTerms` (the landed DNFs' term-lists, written to match the landed defs definitionally:
  `dnf10_eq_dnfVal : dnf10 m = dnfVal dnf10Terms (bitsOf 10 m) := rfl`) and `bitsOf_length`.
- `PremiseEHardToy := ∃ n s b, ESide n ∧ HardSide n s b` — the Target proper's toy form as
  ONE ordinary bound term (Fig 5:65-66), with the certified instances inside.

## THE DECIDE-COST MAP

| Piece | Kernel decides | Proof mass | Risk |
|---|---|---|---|
| size-accounting pair | none | 4 small inductions + omega (mirrors landed foldl/termSat induction shapes) | low |
| `dnf10_eq_dnfVal` / `dnf8n_eq_dnfVal` | rfl on symbolic input (13-way/6-way || vs any — concrete lists) | 2 rfls | moderate (defeq walk; landed check10/check8full prove the same def-level equalities cheap) |
| `bitsOf_length` | none | 1 simp | low |
| hard_side_n8 / hard_side_n10 | one rfl List.all each (10/51 points) + Classical.byContradiction routes (core) | small, over landed receipts | low |
| e_side_n8 / e_side_n10 | none beyond the above | List.mem_range + the landed collapse receipts | low |
| PremiseEHardToy | none | one ⟨·⟩ assembly | none |

Chunking plan: NOT needed for this artifact (no scan, no kernel enumeration beyond the two
trivial alls). If the scale-chain later adds per-window kernel scans, use the apex ruling's
chunking plan (≤40 heavy declarations per file, data modules first, flat composition).

## THE STAGED FILE LIST

- `LeanReceipts/LeanReceipts/PremiseEHardToy.lean` — imports (FIRST): Statement, Rung5
  (receipt_rung5), Rung6 (receipt_collapse8), Solution (receipt10), Rung12Assembly
  (no_correct_12_dnf + A12w), CircuitSubstrateEmbed (l3dnf_embedding + the LCirc
  vocabulary). All landed, all mathlib-free. maxHeartbeats 100000000 + maxRecDepth
  5000000. No sorry, no admit.
- `LeanReceipts/scripts/PrintAxiomsPremise.lean` — the axiom audit probe (the landed
  PrintAxiomsApex pattern).

## THE HONEST ADVANCEMENT STATEMENT (what the landing would and would not establish)

**Would establish**: the E-hardness premise's toy artifact exists as kernel-certified Lean —
the Target proper's two sides (E-computability of the target truth table; size-bounded
circuit resistance on a certificate) both have certified instances, expressed in the circuit
instrument's own size units, with the size window of each certified rung recorded by the
accounting pair. The premise advances from NAME (PremiseTerms' bound terms) to NAME +
TOY ARTIFACT (instances in its own units) — the same advancement shape the apex took from
claimed_uniform_ladder to the staged reduction.

**Would NOT establish**: (i) E-hardness at full scale — the instances are window-level
(n=8/10) and fragment-level (the DNF instrument only; LCirc circuits outside the l3DNF image
are not resisted — the w>2-gate territory, parked); (ii) the premise's discharge — the
premise proper (a function in E hard for SUBEXP circuits, provable in S1₂ — Condition I,
line 861-862) remains open, and the record prices its full form as plausibility, not
theorem (line 977-978); (iii) no P vs NP consequence is derivable — the composition's
terminal condition is unchanged (run 210: "THE TERMINATION-CONDITION IS NOT MET"). The
filters-are-never-verdicts law holds: the instances are window data; the toy E is the
toy's own computability, never evidence about E at scale.

---

## THE FIRST DECISIVE LEAN RUN — RUN RESULTS (2026-12-07, same session)

`lake build LeanReceipts.PremiseEHardToy` — **LANDED** (✔ 40/41, 1.3 s elaboration after
olean loads; PremiseEHardToy.olean exists with a fresh timestamp; log
apex_premise_probe1.log = the failed first probe, apex_premise_probe2.log = the landing).
The axiom audit (scripts/PrintAxiomsPremise.lean, `lake env lean`; log
apex_axcheck_premise.log) — **PASSED, all six heavy names inside the certified norm**:
[propext, Quot.sound]: dnf_size_band (the accounting pair — no choice spent);
[propext, Classical.choice, Quot.sound]: hard_side_n8, hard_side_n10, e_side_n8,
e_side_n10, premise_ehard_toy (the Classical spends are the by-contradiction routes).

Probe lessons banked (for the next session's generator discipline):
- An `intro` before `induction` fixes the quantified variable — the IH then takes only the
  remaining hypothesis (`ih (fun x hx => ...)`), not the variable (apex_premise_probe1).
- `simp only [def]` does NOT normalize `List.length_cons` — add it explicitly when omega
  needs the length equation (probe1's two omega counterexamples were exactly the missing
  `d = b + 1` link).
- Lean 4's `||`-chain is NOT defeq to `List.any`'s right-nested form for symbolic
  booleans — full `simp` with `Bool.or_assoc` aligns them (the dnf10/dnf8n bridge).
- `l3dnf_embedding`'s length condition is `t.length = a.length` — bridge via the
  certificate's own length lemma (`cert5_len`/`cert12_len`) + omega.
- Rewrite direction: `rw [← dnf10_eq_dnfVal m]` turns `dnfVal` into the landed `dnf10`.
- `2^n` atoms are opaque to omega — link them with `have h2pow : 2^n = literal := rfl`.
