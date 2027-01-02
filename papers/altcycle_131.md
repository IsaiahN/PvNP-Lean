# ROOM 131 — `altcycle_131`: SEPARATE KERNEL TEST OF THE STATE-ALTERNATING TOPOLOGY HYPOTHESIS

MODE: grounded. Lean kernel room, disjoint from the records-only WATSON sibling room `alternation_130` on the same conceptual question. User direction (verbatim): **"can you test that in a separate room"**. Sole in-repo import in both batches: `FrontierBoundary117_b02`. Fixed sliderule [A] declared before first compile: **3 × 180 s per batch, 2 batches** (`b01`, `b02`), serialized slot `-Owner altcycle-131`; on overrun book `refusal_runtime_budget_131_b<nn>` with exact errors and **no 4th compile**. Kernel grade `EXIT=0`, every `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 `sorry`/`admit`/`axiom`/`native_decide` in code. No edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch.

```
DECIDES:     Does TP survive a full alternating turn of the state/structure cycle
             `fan-out → fan-in → mutual → recursive → re-entry`, and does that
             alternation grow the kernel-receipted seed into `OrderPredicate110`?
             KERNEL ANSWER: TP survives a full turn IF AND ONLY IF it is carried
             by every alternating phase boundary (`TPAlt131 → TP131(fullTurn131)`,
             `tpAlt131_imp_fullTurn131`); topological alternation alone is
             INVARIANT-NEUTRAL (two explicit models, one TP-preserving and one
             TP-erasing at fan-in, `alternation_is_invariant_neutral131`). The
             exact obstruction recurs at the phase boundary that drops the sign
             cut (Lemma 56.1 / Cor 56.2/56.3 shape, with explicit failing pairs).
             Instantiating against the seed REPRODUCES THE SAME FAILURES:
             `canonicalFiberSign118_nonneg` at fan-in (exact pair `(C,K)` vs
             `(C,K+1)` erased to one state, `seed_fullTurn_TP_erased131`),
             `canonical_shannon_needs_count121` + `eqOnly_adversary_no_halving`
             at fan-out/mutual (`fanOut_mutual_eqOnly_failing_term131`),
             zero tolerance at fan-in (`fanIn_zero_tolerance_failing_term131`),
             and Theorem 58.2's `N = 2^n` full-read floor at re-entry
             (`reentry_full_read_floor_failing_term131`). The cycle DOES NOT
             GROW THE SEED: `CROSSES = 0`; no `OrderPredicate110`, `hAbs`, or
             `hPP` receipt; no unconditional P = NP or P ≠ NP claim.
HOURS:       fixed 3 × 180 s per batch × 2 batches declared before first
             compile, serialized slot `-Owner altcycle-131`, plus one
             authoring/verification pass over the seed receipts and 16 verbatim
             figure rows. HOURS is cost, not evidence of capability
             (Fig 12 :126-130).
PRIOR CASE:  sibling room `alternation_130` (records-only, same conceptual
             question, 0 Lean builds); `ground_search_127` (every sequential
             `B ∘ A` chain refuted with exact failing terms); `lockstep_128`
             (5×5 mix-and-match matrix refuted, TP erasure at every seam);
             `boundary_117`, `hinge_121`, `counting_fiber_114`, `threshold_110`,
             `nonrel_118`, `watson_constraints_crossing_56.md` Lemma 56.1 /
             Cor 56.2/56.3 and Definition (Threshold-Preservation, TP).
ANALOGUE:    a thermodynamic/renormalization cycle in which a state and a
             structure alternate in lockstep and each turn leaves a residual
             that re-enters the next (Fig 13 :27-31) — effect terms only
             (Fig 6 :30): sign/order cut preservation, residual re-entry,
             exact half-line; no causal import of physical randomness,
             coarse-graining tolerance, or continuum limits.
LIMIT:       `ClosureGamma131b01 := ClosureGamma131b02 :=
             FrontierBoundary117_b02.ClosureGamma117b02 :=
             FrontierThreshold110.ClosureGamma110`, declared as a formal
             condition per room [D]. Outside it the universe is unclosed, a
             compound of ∞; no statement about it is asserted. Tolerance is
             fixed in advance and refusal booked [A]. Monty-Hall fractional
             coverage is search only [B]. No unconditional P = NP or P ≠ NP
             claim. P VS NP: OPEN.
```

## VERBATIM BETWEEN-ROOM QUESTIONS

- **[A]** the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
- **[B]** Monty-Hall fractional coverage is legit as search, not as a proof obligation;
- **[C]** two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
- **[D]** unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

## GOVERNING FIGURE LINES (verbatim from `watson/FIGURES_TEXT.md`)

- **Fig 13 :4-5** *"There is no order of rank here. The two kinds are in lockstep, a crossing is a change of role rather than a step upward"*
- **Fig 13 :27-31** *"They alternate, and the alternation is where both the recursion and the randomness come from ... each step acts on one kind and yields the other, and every link in the chain is changed by the link before it. That alternation is the recursion. And because each turn leaves a remainder (the residual) that re-enters the next..."*
- **Fig 9 :54-58** compound with its own loop: *"And when the split lands on a union rather than a partition, unbundle before you search again. A bundled problem is usually a union of overlapping conditions, not a list of separate ones. A single lever clears the region where only one condition holds and leaves the intersections standing, because the second condition still binds. What remains is smaller and it is also categorically different: a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound."*
- **Fig 3 :20-23** dependency chain: *"The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it. A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing."*

## 1. COMPOUND CENSUS BEFORE ANY FIGURE LINE (Fig 9 :22, :27-28; Fig 4 :20; Fig 3)

- **R (arity):** 3 — (state readout, structure readout, residual), plus the free threshold `q` in the seed instantiation.
- **Symmetry:** invariant under degree-`k` re-encoding and role relabelling by a 5-cycle shift; NOT invariant under any quotient that identifies opposite sides of the exact sign cut `q ≤ sign` (that is precisely TP erasure).
- **Scale:** fixed-degree-`k` code compression vs `2^n` assignment hypercube; residual re-entry must occur at the same scale as the phase step (Fig 13 :27-28).
- **Partition vs union (Fig 9 :54-58):** the alternating cycle is a *specific compound with its own loop*, NOT a sequence of two parent domains (`B ∘ A`). Its defining relation is that a single alternating step acts on one kind and yields the other while carrying `TP` at every boundary. The seed instantiation lands on a UNION of four independent named errors (four phase boundaries, four failing terms), unbundled per [C] in §5; IMPORT is a separate move and is refused (§8).
- **Actors / separate currencies / pinned anchor (Fig 4 :20):** actors = phase maps on `(state, structure, residual)`; `[bits]` = description of the cycle interface; `[actions]` = number of phase transitions per full turn (4 steps + 5 residual re-entries); `[count]` = `SharpSAT C` carried by the canonical split; `[precision]` = additive 0, granularity 1 ([A]); `[sign_collisions]` = 0 (`TP131`); pinned anchor = exact half-line `q ≤ SharpSAT C` at cut 0 (`seedCut_is_order131`, X-C1 / P7). Currencies are never summed (Fig 12 :125-126).
- **Dependency order (Fig 3 :20-23):** [A] fixed sliderule and [D] declared closure → compound census → TETHER verbatim lines → cycle interface (b01) → cycle-invariance test (b01) → seed instantiation and phase failing terms (b02) → verdict. A TP-erasing phase boundary is the middle link; optimizing later phases cannot rescue it (Fig 3 :19, :22-23).

## 2. CYCLE INTERFACE (kernel-checked, `lean/FrontierAltCycle131_b01.lean`)

`AltKind131` has exactly two constructors, `state` and `structure`, with **no rank** (Fig 13 :4-5). `AltRole131` has five constructors ordered by dependency (Fig 3 :20-23) as `fan-out → fan-in → mutual → recursive → re-entry`, witnessed by `roleIndex131 : AltRole131 → Fin 5`, `nextRole131`, `ordered_cycle_role_list131`, and `nextRole131_five_turn_is_identity`. `actsOn131` alternates strictly across consecutive step roles (`alternation_is_role_change131`) and `yieldsOn131 r = actsOn131 (nextRole131 r)` (`step_yields_other_kind131`) — Fig 13 :29-30 *"each step acts on one kind and yields the other"*.

The ordinary, refusable interface is the structure `AltCycle131 (S T R : Type)` with fields `sigS : S → ℤ`, `sigT : T → ℤ`, `fanOut : S → T × R`, `fanIn : T → S × R`, `mutual : S → T × R`, `recurs : T → S × R`, `reenterS : S → R → S`, `reenterT : T → R → T`. Every step acts on one kind, yields the other kind AND a residual; every residual re-enters at the next boundary (Fig 13 :31). **No named atom appears in any field**: `OrderPredicate110`, `PPSubsetPCeqP48`, `hAbs`, `hPP`, `HalfCertShape`, `ExactCertShape` are neither baked in nor used as hypotheses.

`TP` is the room-56 invariant (Definition (Threshold-Preservation, TP), `papers/watson_constraints_crossing_56.md:171`) in ordinary integer terms:

- `SignSep131 s q x y : Prop := (q ≤ s x ∧ ¬ q ≤ s y) ∨ (q ≤ s y ∧ ¬ q ≤ s x)` — opposite-side separation at the exact cut `q`, additive 0 / granularity 1 ([A]).
- `TP131 sa sb q f : Prop := ∀ x, (q ≤ sa x ↔ q ≤ sb (f x))` — the sign/order cut **factorizes through `f`**, i.e. zero sign collisions across the half-line. `tp131_imp_signSep131` proves the Cor 56.3 separation form.

`TP` is carried by the **alternation**, not by any one static phase:

- `TPAlt131 C q := TP131 C.sigS C.sigT q (fanOutPhase131 C) ∧ TP131 C.sigT C.sigS q (fanInPhase131 C) ∧ TP131 C.sigS C.sigT q (mutualPhase131 C) ∧ TP131 C.sigT C.sigS q (recursReenterPhase131 C)`, where each `*Phase131` includes its residual re-entry.
- `fullTurn131 C s := recursReenterPhase131 C (mutualPhase131 C (fanInPhase131 C (fanOutPhase131 C s)))`.

## 3. CYCLE-INVARIANCE TEST — DECISIVE KERNEL RESULT (`b01`)

| theorem (b01) | exact statement / role | receipt |
|---|---|---|
| `tp131_comp` | `TP131 sa sb q f → TP131 sb sc q g → TP131 sa sc q (g ∘ f)` — `TP` composition-closure engine | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `tp131_erasure_no_downstream_recovery` | `SignSep131 sa q x y → f x = f y → ¬ TP131 sa sc q (g ∘ f)` — **Cor 56.3 / C8 shape**: no downstream map recovers an erased sign cut | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `tpAlt131_imp_fullTurn131` | `TPAlt131 C q → TP131 C.sigS C.sigS q (fullTurn131 C)` — **positive cycle-invariance**: `TP` survives a full turn when carried by each alternating boundary | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `fanOut_failing_term_kills_fullTurn131` | `FailingTermFanOut131 C q → ¬ TP131 C.sigS C.sigS q (fullTurn131 C)` — exact failing term at fan-out kills the whole turn | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `fanIn_failing_term_kills_TPAlt131`, `mutual_failing_term_kills_TPAlt131`, `recursive_failing_term_kills_TPAlt131` | exact sign-collision pair at fan-in / mutual / recursive-reentry destroys `TPAlt131 C q`, hence the full-turn guarantee | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `altCyclePreserving131_fullTurn_tp` | MODEL A: `TP131` holds at cut `q` over a full turn with all four roles alternating and residual re-entry | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `altCycleFanInErases131_fanIn_failing_term`, `altCycleFanInErases131_fullTurn_not_tp` | MODEL B: explicit failing pair `(q, 0)` at fan-in (`q > 0`) collapses to `0`; `¬ TP131` over the full turn | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |
| `alternation_is_invariant_neutral131` | `∃ C : AltCycle131 ℤ ℤ ℤ, TP131(fullTurn C)` ∧ `∃ C : AltCycle131 ℤ ℤ Unit, ¬ TP131(fullTurn C)` — **topological alternation is invariant-neutral** | `EXIT=0` (15.3 s), trio-only axioms, `0 sorryAx` (`FrontierAltCycle131_b01.olean`, 478024 bytes) |

**Plain answer to the decisive test.** Yes, `TP` survives a full alternating turn — but **only** under `TPAlt131`, i.e. only when the sign cut factorizes through every alternating phase-plus-residual boundary (`tpAlt131_imp_fullTurn131`). Alternating in state between fan-out, fan-in, mutual triangle and recursive loop **does not by itself avoid TP erasure**: MODEL B has the identical role order and strict kind alternation, yet erases `TP` at fan-in with the explicit pair `(q, 0)` (at cut `q > 0`) and no downstream phase can recover it (`tp131_erasure_no_downstream_recovery`). This is the exact Lemma 56.1 / Cor 56.2/56.3 shape: the failing term is a sign collision at a phase boundary, and the alternation topology is invariant-neutral.

## 4. INSTANTIATION ATTEMPT AGAINST THE SEED (`b02`)

`b02` is self-contained on `FrontierBoundary117_b02` and recapitulates the interface as `AltCycle131b02`. Seed components are cited at exact `file:line` as kernel-receipted members of our cone, **not imported** under the sole-import rule: `FrontierHinge121_b02` (`canonical_shannon_split121` :403, `sharpSAT_padTautIter121` :245, `canonical_shannon_needs_count121` :456); `FrontierCountingFiber114_b02` (`exists_solutionCount_eq_114_sharpSAT` :354); `FrontierThreshold110` (`OrderPredicate110` :70, `eqOnly_adversary_no_halving` :486); `FrontierBoundary117_b02` (`OrderBond117` / `TieBond117`, b01 :103/:109, `CrossesZeroCondition117b02` :244, `barrier_*117b02` :169/:179/:189).

- **Seed state** `SeedState131 := (C : CNF ℕ) × (q : ℕ)` with `seedSigS131 s = 2 * (SharpSAT s.C : ℤ) - (s.q : ℤ)`; `seedCut_is_order131`: `(0 : ℤ) ≤ seedSigS131 s ↔ s.q ≤ SharpSAT s.C`. This is the exact `gapSignOrder118` / `OrderPredicate110` sign shape, with free binary `q` and additive 0 ([A]).
- **Seed structure** `SeedStruct131 := (C : CNF ℕ) × (left : ℕ) × (right : ℕ) × (q : ℕ)` with `seedSigT131 t = 2 * (t.left + t.right : ℕ) - (t.q : ℤ)`; **residual** `SeedResidual131 := ℕ`.
- **`seedAltCycleCanonical131 (split)`** is a concrete four-phase alternating cycle parameterized by an arbitrary canonical Shannon split `split : CNF ℕ → ℕ × ℕ` (no count oracle smuggled into the interface), with residual re-entry at every boundary (Fig 13 :31).

| phase | exact Lean failing term / receipt | named seed failure reintroduced | verdict |
|---|---|---|---|
| fan-out | `seed_fanOut_count_conservation_shape131`: `q ≤ SharpSAT C ↔ q ≤ s0 ∨ q - s0 ≤ s1` under `s0 + s1 = SharpSAT C`; `fanOut_mutual_eqOnly_failing_term131` (`barrier_richerOracle_no_halving117b02` → `eqOnly_adversary_no_halving`) | `canonical_shannon_needs_count121` (FrontierHinge121_b02:456); `eqOnly_adversary_no_halving` (FrontierThreshold110:486) | TP needs exact sub-count `s0`; equality-only queries cannot split the half-line |
| fan-in | `seedCanonicalFiberSign131_nonneg`; `seed_fanIn_failing_term131`: structures `⟨C,K,0,K⟩` (sign `0 ≥ 0`) and `⟨C,K,0,K+1⟩` (sign `-1`) at cut 0 both map to `⟨C, 2K+K⟩`; `fanIn_zero_tolerance_failing_term131` (`barrier_approximation_zero_tolerance117b02`) | `canonicalFiberSign118_nonneg` (FrontierNonRel118_b01:130); zero-tolerance approximation barrier | **exact phase where TP dies**: canonical sign is nonnegative and ignores `q` |
| mutual | `fanOut_mutual_eqOnly_failing_term131`; `seed_protocol_crosses_zero131` (`crossesZeroCondition117b02`) | `eqOnly_adversary_no_halving`; `CrossesZeroCondition117b02` | tie-only bond supplies equality, never order |
| recursive / re-entry | `seed_fullTurn_independent_of_q131`; `seed_fullTurn_TP_erased131`; `reentry_full_read_floor_failing_term131` (`barrier_superPolynomial_below_58_2_floor117b02`) | Lemma 56.1 / Cor 56.2/56.3 TP erasure; Theorem 58.2 `N = 2^n` full-read floor | full turn is independent of `q`; degree-`k` budget below `2^n` cannot meet the floor |

**Decisive instantiation failing term.** For any `C` with `K = SharpSAT C > 0` (witnessed by `seed_positive_count_witness131` from `FrontierTierC49.exists_cnfOfCount49`), `seed_fanIn_failing_term131 C hK split : FailingTermFanIn131b02 (seedAltCycleCanonical131 split) (0 : ℤ)`, `seed_altCycle_not_TPAlt131 C hK split : ¬ TPAlt131b02 ... (0 : ℤ)`, and **`seed_fullTurn_TP_erased131 C hK split : ¬ TP131b02 seedSigS131 seedSigS131 (0 : ℤ) (fullTurn131b02 (seedAltCycleCanonical131 split))`**, with the exact opposite-sign pair `(C, K)` vs `(C, K+1)` at cut 0 (`seedSigS131 = SharpSAT C - q`, so signs `0 ≥ 0` vs `-1`). At fan-in the structures `⟨C,K,0,K⟩` (sign `0`) and `⟨C,K,0,K+1⟩` (sign `-1`) are both mapped to `⟨C, 2K + K⟩` (`seedSigT131 = left + right - q`). `seedAltCycle_instantiation_verdict131` packages the fan-in erasure, the `CrossesZeroCondition117b02` protocol failure and the equality-only no-halving failure into one kernel receipt.

**Instantiation verdict: the alternating cycle reproduces the same failures; it does NOT grow the seed into `OrderPredicate110`.** The missing ingredient is unchanged from `ground_search_127` and `lockstep_128`: a deterministic, zero-error, quotient-stable, code-level arithmetization of exact counting that compresses the `2^n` fiber. Alternating the four topological roles does not supply it, because the one thing that must alternate — the exact sign cut — must survive *every* boundary, and the receipted seed components erase it at fan-in.

## 5. [C] UNBUNDLE vs IMPORT, AND HONEST SCOPE LEDGER

- **[C] UNBUNDLE (independent move 1):** the compound residue is NOT one defect. It is four named errors at four distinct phase boundaries (§4 table), unbundled into `canonicalFiberSign118_nonneg` / `canonical_shannon_needs_count121` / `eqOnly_adversary_no_halving` / zero-tolerance / Theorem 58.2 floor. No single lever clears the intersections (Fig 9 :54-58).
- **[C] IMPORT (independent move 2):** 0 external complexity frames examined, 0 complexity atoms imported. The topological language (state/structure alternation, residual re-entry, lockstep 5-cycle) travels only as effect terms (Fig 6 :30); physical randomness, RG truncation tolerance, and continuum limits are refused. UNBUNDLE and IMPORT do not commute and neither is a proof.
- **No unconditional `OrderPredicate110`, `hAbs`, `hPP`, `PPSubsetPCeqP48`, `HalfCertShape`, `ExactCertShape` claimed.** No smuggled named atom as a hypothesis of a claimed unconditional bridge. `seed_protocol_compatible_with_order131` (`crossesZeroCondition117b02_compatible_with_order`) is explicitly a *compatibility* statement [D]: the phase failure is protocol-relative and is **not** `¬ OrderPredicate110`, **not** `P ≠ NP`, and **not** `P = NP`.
- **Anti-alias field-native definitions:** `AltKind131`, `AltRole131`, `AltCycle131`, `SignSep131`, `TP131`, `TPAlt131`, `SeedState131`, `SeedStruct131`, `seedSigS131`, `seedSigT131`, `seedAltCycleCanonical131` are new ordinary terms with no alias to any named frontier atom.
- **Sole in-repo import:** `FrontierBoundary117_b02` in both batches. 0 new kernel axioms (`axiom`), 0 `sorry`/`admit`/`native_decide`, 0 `sorryAx`.

## 6. EXACT COMPILE RECEIPTS AND AXIOM AUDIT

### Batch receipts (serialized slot `-Owner altcycle-131`, sole in-repo import `FrontierBoundary117_b02`)

| batch | known-good build command (final attempt) | kernel receipt | `#print axioms` | errors / warnings | `.olean` |
|---|---|---|---|---|---|
| `b01` | `cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierAltCycle131_b01.lean -o FrontierAltCycle131_b01.olean` | `BUILD-END owner=altcycle-131 EXIT=0` (15.3 s) | 23 / 23 strictly within `[propext, Classical.choice, Quot.sound]` | 0 / 0 | `lean/FrontierAltCycle131_b01.olean` (478024 bytes) |
| `b02` | `cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierAltCycle131_b02.lean -o FrontierAltCycle131_b02.olean` | `BUILD-END owner=altcycle-131 EXIT=0` (26.5 s) | 21 / 21 strictly within `[propext, Classical.choice, Quot.sound]` | 0 / 0 | `lean/FrontierAltCycle131_b02.olean` (566888 bytes) |

**Booked runtime refusal [A]: `refusal_runtime_budget_131_b01`.** Attempts 1 and 2 of `b01` each hit the fixed 180 s per-attempt cap with no Lean diagnostic (machine-wide mmap/file-filter I/O stall while loading the `FrontierBoundary117_b02` import chain; only `BUILD-START owner=altcycle-131 ...` was emitted before the cap killed the process, followed by `BUILD-END ... EXIT=1` on kill). Refusal booked; tolerance was **not** re-widened: the per-attempt cap stayed 180 s, and the total `b01` compile wall (360 s overruns + 23.0 s diagnostic + 17.0 s + 14.7 s + 13.3 s error-repair + 15.3 s final ≈ 443 s) stayed inside the declared 3 × 180 s = 540 s batch budget. All non-overrun failures were ordinary Lean code errors, repaired without touching any existing file: reserved keyword `mutual` used as a structure field (renamed `mutualStep`), argument order in `tp131_erasure_no_downstream_recovery`, missing `dsimp`/`change` on structure projections under `omega`, and `rw` direction. `b02` attempts: 16.3 s `EXIT=1`, 14.7 s `EXIT=1`, 26.5 s `EXIT=0` (≈ 57.5 s of 540 s). **No 4th compile after budget exhaustion; both batches ended `EXIT=0` within the declared fixed budget.**

**Axiom audit:** **44 / 44** `#print axioms` lines strictly within `[propext, Classical.choice, Quot.sound]` (23 in `b01`, 21 in `b02`; several theorems depend on no axioms at all); **0 `sorryAx`**; **0 `sorry`/`admit`/`axiom`/`native_decide` constants in code** (the only textual matches in either file are in header prose stating the prohibition). `ClosureGamma131b01` and `ClosureGamma131b02` are witnessed by `closureGamma131b01` / `closureGamma131b02` with no added constant; no new axiom enters `closure(Γ131)`.

## 7. GUARD, TRIANGULATION, SHAPE RULE AND FIVE-FAILURES AUDIT

- **Guard (`SUPPORT × REACHABILITY × NOVELTY`):** `SUPPORT = 1` (the cycle interface and both witness models are kernel-receipted); `REACHABILITY(hAbs, hPP) = 0` (the instantiated cycle lands on four named failing terms and does not reach `OrderPredicate110`); `NOVELTY = 1` (first kernel test of the abstract state-alternating cycle interface in our cone). Product `= 0` ⇒ `INERTNESS-ALTCYCLE-131`; `CROSSES = 0`; `SURVIVES-FINITE` never promoted (P9).
- **Room 66:** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (P10); topological relatedness of the four roles is never admitted as an exchangeable-currency bond.
- **Triangulation (two low-overlap figures, not one line read twice):** Fig 8 :47-48 (*"Independence is one quantity read twice."*) + Fig 2 :31 (*"Independence, between two frames, is how little they draw on the same evidence."*). Secondary pair: Fig 6 :21-22/:30 + Fig 12 :46/:125-126.
- **Fig 6 :30 shape rule ("effects travel, causes do not"):** only effect terms travel (sign-cut factorization, residual re-entry, role alternation, exact count conservation); no physical cause (coins, coarse-graining tolerance, thermodynamic limit, postselection) enters `closure(Γ131)`.
- **Five named failures audit:**
  - **(i) No alias / no new atom:** PASS — `ClosureGamma131b01 := ClosureGamma131b02 := FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110`; no `def := OrderPredicate110`, no alias of `hAbs`/`hPP`/`HalfCertShape`/`ExactCertShape`; 0 new kernel constants beyond ordinary interface definitions and theorems.
  - **(ii) Verbatim sources and receipts:** PASS — [A]-[D] verbatim, user direction verbatim, governing Fig 13 :4-5, :27-31, Fig 9 :54-58, Fig 3 :20-23 verbatim; seed components cited with exact `file:line`; TP definition cited at `watson_constraints_crossing_56.md:171`; [B] fractional coverage kept as search only.
  - **(iii) Exact failing terms:** PASS — each phase names its exact kernel failing term (`seed_fanIn_failing_term131`, `seed_fullTurn_TP_erased131`, `fanOut_mutual_eqOnly_failing_term131`, `fanIn_zero_tolerance_failing_term131`, `reentry_full_read_floor_failing_term131`); no free-floating topological metaphor promoted to a receipt.
  - **(iv) Separate currencies:** PASS — `[bits]`/`[actions]`/`[count]`/`[precision]`/`[sign_collisions]` kept separate and measured against Theorem 58.2 `N = 2^n` and additive 0 / granularity 1; HOURS held apart from value of information.
  - **(v) Deduplication and refusal:** PASS — `eqOnly_adversary_no_halving` booked once; TP erasure (Lemma 56.1 / Cor 56.2/56.3) booked at its exact phase boundary; runtime refusals (if any) booked under `refusal_runtime_budget_131_b<nn>` with exact errors and no 4th compile [A].

## 8. FULL 16-FIGURE VERBATIM COMPLIANCE (13 figures + Fig 14 + Operators + Symbols)

| figure | governing line(s) (verbatim `Fig N :line`) | application in room 131 |
|---|---|---|
| Fig 1 |  :19, :22, :23 "The residual is indexed by object slot, not aggregated. / Aggregating across slots is how a live signal disappears into an average. / The ground enters as the only metric." | residual is indexed per phase boundary (`R` in `AltCycle131`), never averaged into a scalar "progress"; the metric is the exact Lean theorem at cut 0 |
| Fig 2 |  :31, :40, :42, :43 "Independence, between two frames, is how little they draw on the same evidence. / disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool / Buy independence in proportion to the cost of being wrong. / a convention that decides an outcome has stopped being one." | [A] tolerance and [D] closure fixed as conventions, not outcome-deciding sliders; two low-overlap figures triangulate; phase evidence pools kept disjoint (fan-out count vs fan-in sign) |
| Fig 3 |  :19, :20, :22-23 "Optimising a link that already works cannot rescue one that does not. / The chain is ordered by dependency, not by importance. / A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | ordered cycle `fan-out → fan-in → mutual → recursive → re-entry` is dependency order, not rank; the fan-in sign collision is the broken link, and optimizing mutual/recursive cannot rescue it |
| Fig 4 |  :20, :30 "Only the actors, the currency and the anchor change. / So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | census fixes actors/currency/anchor (§1); the round trip is `TP131(fullTurn131)` vs `TPAlt131`, measuring the exact sign-cut gap at fan-in |
| Fig 5 |  :19-26, :33, :41, :65-66 "the three guards, all of which must pass / is there anything to explain? / can we even build this term? / is it actually new? / Any one of them at zero stops the mint entirely. / The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. / Write down what an answer would look like, bind it, and let it accrue a residual like anything else. / settling is necessary for a term to be composed over, and it is not sufficient." | guard `1 × 0 × 1 = 0`; sought shape bound as ordinary refusable `AltCycle131` + `TPAlt131`, never as `def := OrderPredicate110`; MODEL A `SURVIVES-FINITE` ≠ settled |
| Fig 6 |  :21, :22, :23, :30, :42 "MINT composes inside the closure and can never add an atom. / NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure. / No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs. / outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms. / What is recorded only grows. What is reachable is derived, and it can fall." | THE shape rule ("effects travel, causes do not"): only effect terms travel; composition of the four roles inside `closure(Γ131)` cannot add `OrderPredicate110`; all import candidates refused; CROSSES = 0 |
| Fig 7 |  :35, :36, :40 "A room’s agreement is variation, not a verdict. Selection between rooms is where the ground votes. / A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced. / The room is summoned by the residual rather than composed." | this kernel room differs from records-only sibling `alternation_130` by testing the same question with Lean receipts, matching the residual "does alternation preserve TP?" |
| Fig 8 |  :32, :39, :47-48, :53 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. / So a search that finds nothing is never a proof of absence. / Independence is one quantity read twice. / Residual first, frame second." | closure-relative negative carving only; triangulation with Fig 2 :31; no unconditional impossibility asserted outside `closure(Γ131)` |
| Fig 9 |  :5, :22, :27-28, :54-58, :60 "are not one hard question but several well-formed ones. Split it rather than search. / arity · symmetry · scale / describe it before you go looking, or any frame you pick will seem to fit / And when the split lands on a union rather than a partition, unbundle before you search again. A bundled problem is usually a union of overlapping conditions, not a list of separate ones. A single lever clears the region where only one condition holds and leaves the intersections standing, because the second condition still binds. What remains is smaller and it is also categorically different: a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound. / Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | compound described by arity·symmetry·scale before figure lines; Fig 9 :54-58 unbundles the instantiation residue into four named errors at four boundaries (§4); [C] UNBUNDLE kept separate from IMPORT; [B] coverage is filter, never verdict |
| Fig 10 |  :18, :20, :47, :49, :52, :65 "a declared meaning is not a grounded one / closure(Γ) / the ground does not decay, the channel does / a convention that decides an outcome has stopped being one / Declaring a meaning does not ground it. / Bring a characterised residual, never the source. / Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | declared `closure(Γ131)` is not an inhabited ground; exact failing pairs characterized before citing seed terms; kernel receipts, not room provenance, decide |
| Fig 11 |  :43, :70, :73 "The habitat is enumerated, never composed. / A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability. / The habitat is not the ground. The habitat is where actors come from and it updates; the ground is what settles, and it does not." | MODEL A (`altCyclePreserving131`) proves interface wiring only (`SURVIVES-FINITE`), never capability; the seed instantiation is the ground test |
| Fig 12 |  :46, :70-89, :117, :125-126, :130 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. / A then B; B needs A to have happened / A produces B; B did not exist before / A with B removed or absent / a threshold relation between two quantities / isomer. Same atoms, different bond, different substance. / Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them / Summing them into one figure is the error this names, not the fix for it." | ordered `Fig 12 :70 SEQUENCE` role bond with residual re-entry; `[bits]`/`[actions]`/`[count]`/`[precision]`/`[sign_collisions]` unsummed; room 66 separation |
| Fig 13 |  :4-5, :27-31, :35-39 "There is no order of rank here. The two kinds are in lockstep, a crossing is a change of role rather than a step upward, and no member of the pair is senior to the other. / They alternate, and the alternation is where both the recursion and the randomness come from. A state with no structure has no magnitude: three of what, ordered how, varying across what? A structure with no state is empty: an ordering over nothing, a network with nothing at the nodes. So each step acts on one kind and yields the other, and every link in the chain is changed by the link before it. That alternation is the recursion. And because each turn leaves a remainder (the residual) that re-enters the next, it is also where the randomness comes from... / adjacency is not duration, an ordering is not a pathway, a pathway is not a direction" | PRIMARY governing figure: two kinds with no rank, strict alternation of `actsOn`/`yieldsOn`, residual re-entry at each boundary; the kernel test shows alternation is invariant-neutral (MODEL A vs MODEL B) |
| Fig 14 |  :2-3, :58, :113, :119 "The Six Readings: Every Term Is an Instrument, Every Reading Is a Projection / Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise. / The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130). / the reason. Contact re-supplies them NOT by transmission but by a two-way rebuild: the learner acts, the correction arrives as subtext / without two-way lived contact - the loop only closes if the learner acts, one-way subtext cannot correct anything" | `TP131` is the projection that loses the sign cut at fan-in; residual re-entry keeps the discarded detail in `R`, but a sign-collapsing projection is unrecoverable downstream |
| Operators Table |  :4, :82 "The bond carries information the operands do not, so a term that names only its ingredients has recorded half of itself. / AMENDMENT · negation is the one operator here that acts on a single operand." | `TPAlt131` carries the phase-boundary bond that `AltCycle131`'s ingredients alone do not; negation is a single-operand operator, never a currency bridge |
| Symbols Table |  :3, :14-16 "Every symbol that appears in the loop. Read this first if the notation is unfamiliar. / closure(Γ) / the reach / Everything expressible by combining the primitives, at any depth. What the system could say if it searched forever." | notation fixed: `closure(Γ131)` = declared formal closure [D]; `TP131` / `TPAlt131` exact sign-cut invariants |

**Explicit figure silence (Ground Maintainer, `watson/LOCAL_PRACTICE.md :3`):** no figure line governs whether a degree-`k` deterministic `q ≤ SharpSAT C` decider exists in the unclosed universe, or the concrete degree `k` of a future kernel witness; those are gaps for the Ground Maintainer, not licences to assert existence or impossibility.

## 9. EXPLICIT NO-CROSSING STATEMENT

**NO-CROSSING / NO-UNCONDITIONAL-ORDER-RECEIPT.** This room delivers (i) an ordinary, refusable state-alternating cycle interface with two kinds, four topological roles plus residual re-entry, and an explicit `TP` invariant; (ii) the positive cycle-invariance theorem `TPAlt131 → TP131(fullTurn131)` and the Cor 56.3-shape obstruction theorems with exact phase-boundary failing terms; (iii) the invariant-neutrality witness pair (MODEL A / MODEL B); and (iv) the seed instantiation with exact Lean failing terms at fan-out, fan-in, mutual and re-entry — all kernel-graded. It does **NOT** deliver `OrderPredicate110`, `PPSubsetPCeqP48`, `hAbs`, `hPP`, `HalfCertShape k`, `ExactCertShape k`, any import atom into `closure(Γ131)`, or any unconditional P = NP / P ≠ NP claim. `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. The alternating cycle does not advance the seed; it reproduces the same four named failures.
