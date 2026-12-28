# Tier C42 — Arora–Barak Lemma 17.7, nontrivial direction (`PP = P ⇒ #P = FP`)

PARALLEL ROOM 1/3, MODE: grounded. Disjoint file: `lean/FrontierTierC42.lean`
(namespace `FrontierTierC.TierC42`). Sibling rooms tierc_43 and tierc_44 untouched.

## Before-room closure declaration ([D])

`closure(Γ)` = in-repo TierC up to `FrontierTierC41` + TierB CLOSED (`3a4d9136`)
+ cslib-frontier pinned rev `4e3058677529fddd9cbef66184387b976c00e4b0`.
Declared in-file as `ClosureGamma42`, witnessed by `closureGamma42`. No `hAbs`
or `MissingSharpCountToPNeNP40` hypothesis introduced or inhabited. No
unconditional P=NP / P≠NP claim.

## Single question and verdict

Question: over cslib's `PP`, `SharpP`, `GapP`, `ComputableInPolyTime`
definitions, prove `PP = P → #P = FP` (Arora–Barak Lemma 17.7, PDF p.345,
eq. (17.2)), in cslib's exact encoding-indexed class-equality form.

**VERDICT: DISCHARGED (kernel-checked, constructive).**

- `FP enc := {f : α → ℕ | ComputableInPolyTime f enc encNat}` (cslib's exact
  binary-output effect term for `#P = FP`).
- `PEqPP42 := ∀ {β : Type} (encβ : β ↪ List Bool), PP encβ = P encβ`
  (same encoding-uniform convention as `PEqNP40` in `FrontierTierC40`).
- `SharpPEqFP42 := ∀ {α : Type} (enc : α ↪ List Bool), SharpP enc = FP enc`.
- `pp_eq_p_imp_sharpP_eq_FP42 : PEqPP42 → SharpPEqFP42`.
- `pp_eq_p_imp_sharpP_eq_FP_enc42 (hPP : PEqPP42) (enc) : SharpP enc = FP enc`.
- `pp_eq_p_pair_imp_sharpP_eq_FP42
  (hPair : PP (encProd enc encNat) = P (encProd enc encNat)) :
  SharpP enc = FP enc` — the exact constructive content at one encoding.

### Proof architecture (two independent moves, [C])

1. **IMPORT / GAP-P PP THRESHOLD.** cslib's `setOf_le_mem_PP` (via
   `GapP.add_mem`, `GapP.sub_mem'`, `mem_SharpP_of_polyTime`,
   `mem_PP_iff_exists_GapP`) already proves
   `{x : α × ℕ | x.2 ≤ f x.1} ∈ PP (encProd enc encNat)` for every
   `f ∈ SharpP enc`. This is cslib's receipt for the textbook's `M_N + M`
   majority test `N + #M(x) ≥ 2^m`, with the threshold `N` supplied as part of
   the query instead of hardcoded per input length. `PEqPP42` at
   `encProd enc encNat` yields a Boolean poly-time decider
   `D (a, k) = true ↔ k ≤ f a`.
2. **MANUFACTURE / THE NAMED BRIDGE `BinarySearchUnderPP42`.** A deterministic
   binary search `searchStep D a (lo, j)` encoded in `encProd encNat encUnary`
   (binary `lo`, unary `j ≤ r(|enc a|)+1`) is certified poly-time via
   `ComputableInPolyTime.iterateWith_spec` with invariant
   `s.2 = N a - i ∧ s.1 ≤ f a ∧ f a < s.1 + 2 ^ s.2` and explicit
   `PolyBounded` state size `(r(|enc a|)+1)*4+2`. Correctness is
   `searchStep_eq_binaryStep` + `BinarySearch.fst_iterate_step`;
   `sharpP_mem_FP_of_threshold_mem_P` discharges the bridge, and
   `mem_SharpP_of_polyTime` supplies the reverse inclusion `FP ⊆ #P`.

### Refusal booked in advance ([A])

`PointwisePPToSharpP42 := ∀ enc, PP enc = P enc → SharpP enc = FP enc` with ONLY
the single-encoding hypothesis is **NOT claimed**. The threshold language lives
at `encProd enc encNat`; the uniform `PEqPP42` hypothesis is exactly what makes
its `P` decider available. This is a fixed scope boundary, not a widened
sliderule. Monty-Hall fractional coverage ([B]) was search only, never a proof
obligation. Two named errors unbundled ([C]): (1) missing `GapP`/`PP` threshold
(imported), (2) missing binary-search-to-FP bridge (manufactured). Closure is a
formal condition per room ([D]); no unclosed-universe claim.

## Build receipt

Command:
`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-42 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierTierC42.lean -o FrontierTierC42.olean"`

`BUILD-END owner=tierc-42 EXIT=0`; 0 errors, 0 warnings, 0 `sorryAx`;
`#print axioms` on all 7 calibration constants reports exactly
`[propext, Classical.choice, Quot.sound]`. Compile attempts: 3 of 3 (within
3 × 180 s budget); verified `NO_LEAN_PROCESSES` after final build. File size:
16,099 bytes (< 100 KB). No `native_decide`, `sorry`, `admit`, `axiom`, or new
external theorem claimed as a receipt.

## Between-loop aggregate (in order)

- **WHERE DID YOU START:** `closure(Γ)` as declared above; single question
  `PP = P ⇒ #P = FP` in cslib's class-equality form; textbook PDF p.345
  (`M_N + M`, `N + #M(x) ≥ 2^m`) and tierc_44's static inventory §7 B2.
- **WHAT TRACTION:** Found `setOf_le_mem_PP` (GapP-built PP threshold) and
  `BinarySearch.fst_iterate_step` + `ComputableInPolyTime.iterateWith_spec`,
  which together discharge the full constructive proof with no new axioms.
  Three compile attempts: API/arithmetic friction only (Bool direction of
  `mem_P`, `binary_two_pow` unary input, `Nat.pow_lt_pow_right` base `1 < 2`,
  opaque `let N` in `omega`), all resolved.
- **STILL OPEN:** `PointwisePPToSharpP42` (single-encoding hypothesis only,
  booked refusal); the other half `P = NP ⇒ PP = P` and hence
  `MissingSharpCountToPNeNP40` remain untouched and uninhabited.
- **AGGREGATE SURFACED:** The compound "Arora–Barak Lemma 17.7" splits into
  (i) `GapP`/`PP` threshold already in cslib, (ii) deterministic binary search
  to FP now built, and (iii) the converse `PP = P ⇒ P = NP` (out of scope).
- **STATUS PER QUESTION:** (i) MUST, imported; (ii) MUST, kernel-checked;
  (iii) OUT OF SCOPE; `PointwisePPToSharpP42` BOOKED NOT CLAIMED.
- **WHICH ARE ROOMS:** No new room opened; strictly pointwise `PP enc = P enc`
  is a named boundary of this room, not a re-widened tolerance.
- **TRAVERSAL:** SEARCHED pinned cslib-frontier `PP`, `SharpP`, `GapP`,
  `Oracle/PP`, `Oracle/CountingEquivalence`, `Counting/OracleSpace`,
  `SharpP/MetricOracle`, `PolyTimeLoops`, `Binary.lean`, `BinarySearch.lean`;
  INWARD to exact statements; NO OUTWARD import.
- **CONTRACTION:** `PP = P ⇒ #P = FP` contracts to two single named steps:
  `setOf_le_mem_PP` + `BinarySearchUnderPP42`; zero residual from GapP closure
  or from `#P` completeness.
- **SHAPE AS ANSWER:** `SharpP enc = {f | ComputableInPolyTime f enc encNat}`
  under `PP = P` uniformly over encodings, with the pair-encoding form
  isolating exactly the hypothesis needed.
- **TRANSFER AUDIT:** All cited names/statements from pinned rev
  `4e305867...`; TierC up to `FrontierTierC41` unchanged; no claim transferred
  from `papers/`; no sibling file touched.
- **DEPTH:** One closure, one question, two named moves, one build receipt.
- **DISTANCE (Doppler):** N_before = 1 theorem (`PP = P ⇒ #P = FP`, absent);
  N_after = 1 discharged theorem + 1 named binary-search bridge + 1 booked
  pointwise refusal; distance closed = constructive binary search, distance
  remaining = single-encoding-only collapse and the converse direction.
- **PATH MAPPING:** `GapP` → `PP` threshold → `P` decider → binary search →
  `FP`, with `mem_SharpP_of_polyTime` closing the equality.
- **MANUFACTURE:** `searchStep`, `searchStep_eq_binaryStep`,
  `sharpP_mem_FP_of_threshold_mem_P`, `binarySearchUnderPP42_holds`,
  `pp_eq_p_pair_imp_sharpP_eq_FP42`, `pp_eq_p_imp_sharpP_eq_FP42`,
  `pp_eq_p_imp_sharpP_eq_FP_enc42`; no new axiom or receipt.
- **COST PROFILE:** 3/3 compile attempts, 16,099 bytes, 0 warnings, trio axioms
  only, no child `lean` left running.
- **WORK SPLIT:** Search/read heavy (~census of ~20 cslib modules), kernel
  construction moderate (~240 lines of Lean), build slot serialized via
  `lean-build-slot.ps1` owner `tierc-42`; explicit-file local commit only, no push.

Commit: the single explicit-file commit containing
`lean/FrontierTierC42.lean` and this report (hash reported in the room reply).
