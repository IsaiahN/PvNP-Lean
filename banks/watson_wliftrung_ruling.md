# THE RECURSIVE WATSON/TETHER RULING — THE WINDOW-LIFT TRANSFER'S FIRST EXERCISE + THE w = 2 FRAGMENT GATE

Rung (a) + rung (b) of the run-740 triage, coupled. Status at close: **BOTH RUNGS CLOSED, KERNEL-CHECKED, ZERO SORRIES, ALL STAGED FILES COMPILED (exit 0) — no open analysis questions remain; the only lean runs left are the re-runs anyone may want, and there are none required.**

---

## THE TETHER HEADER (five lines)

- **DECIDES:** the w = 2 fragment gate (DatumW2 = `MisclassAtPF cert6s2 2 2 6 p6`) is **TRUE** — decided on paper first (brute force over the full 266-entry syntactic domain: 0 gate62_off violations, 0 dodge triples over the 34 achievable 6-point signatures), then kernel-checked by two INDEPENDENT routes (the projection route and the sig-level transfer route). The window-lift transfer's first exercise is **COMPLETED** as the sig-level pair-transfer at the (6,2) window; the 64-input `WindowLift` def's rest half is named, measured, and — after this campaign — **consumed nowhere**.
- **HOURS:** ~1 session. The paper-checks were minutes each (PowerShell over the literal sig data); the compiles were minutes each (the largest single file, B5QWL62RestCov, ran the 1156 + 57 bounded decides in under the beat); the fixes were 12 mechanical round-trips (list-shape branch swaps, `interval_cases` substitution hazards, v4.36 API drift, rw-direction, `Bool.or x false` non-reducibility). The corpus estimate ("the transfer's first exercise is new research") is REFUTED for the (6,2) window: the projection route dissolves it.
- **PRIOR CASE:** run 728 (the W3 counterexhibit — the same projection-analysis route decided w = 3 FALSE on paper first, tiny kernel cost); run 698 (the wired 6s2 datum, the window lifts remaining the honest hypotheses); run 731 (the small branch, the transfer consumed nowhere); run 734 (the U_cert bounded split, the four-window filter certified); the banked kernel laws (kernel-sharing, destructuring-role, side-condition-pinning, over-unfolding, the deep-decide memory wall).
- **ANALOGUE:** the W3 probe's own shape (B5QProbeW3Run) — the paper-first projection table + rfl facts + extraction lemmas. The W2 run mirrors it with the sign FLIPPED: at w = 3 the projection table ADMITS a separating 3-wire head (the falsifier); at w = 2 the table FORBIDS it (the pigeonhole goes the other way — every pt6_2-firing 2-wire row-collides with an OFF point).
- **LIMIT:** this closes the (6,2) window only. The 64-input OR-pair coverage (the `WindowLift` def's full rest half) remains a named residual (~2·10^10 decide-steps, deliberately not staged); NOTHING banked consumes it after this campaign. The 8-windows keep their banked negatives; no uniform ∀-s claim exists anywhere. The falsifier's negative is a FILTER — this maps the width boundary, it decides nothing about SAT or circuits.

## THE RECORD'S READING (what the record says the exercise is)

Grep of TETHER_VPVNP_TRANSFER_RECORD.md (runs 698, 728, 730, 731, 734, 740):

- run 698: the window lifts are "the never-proven lifts — the honest form at every window"; the gate half is kernel-checked (`census*_fun_complete`), the rest half is the banked padding closure, the transfer to the unbounded fragment quantifier is NOT kernel-checked.
- run 728: the W3 verdict — ProbeW3 REFUTED by the 3-wire head gate on [0,1,2]; "impossible at w = 2 (every ON point collides with an OFF cert point — exactly why prodDodgeFree6s2_eval holds)"; the w = 2 fragment-level question named the OPEN GATE.
- run 740: this campaign — "the transfer's exercise IS the w = 2 gate's instrument; the projection-analysis route that decided the w = 3 probe on paper first, now applied to w = 2".

## THE PROJECTION ANALYSIS (the paper-first decision, verified exhaustively)

The fragment pair (g, rest) is a DODGE iff its six signature rows (the five
cert points + p6) equal the target (T,F,T,F,T,F): fires at the three ON cert
points, silent at the two OFF cert points and at p6. Three facts pin it:

1. The pair's eval splits per gate: `midEvalR g a || (midEvalR r1 a || midEvalR r2 a)` (each gate ≤ 2 wires, all < 6 — the support/width hypotheses).
2. Silence at an OFF point forces EVERY gate silent there; correctness at pt6_2 (the banked label true) forces SOME gate to fire at pt6_2.
3. **No 2-wire gate can fire at pt6_2 while silent at all three OFF points** — the bit-level collision table (the level `midEvalR_congr` consumes): pt6_2 = [T,F,F,F,F,F] agrees with pt6_3 = [T,F,T,...] on wires {0,1} and {0,3..5}, with p6 = [T,T,F,...] on wires {0,2}, and with pt6_1 (all-false prefix) on every wire set not containing 0; duplicate wires collapse to the one-wire behavior and die the same way.

Therefore every cert-correct support-2 width-6 fragment pair ERRS at p6 —
**DATUMW2 IS TRUE**, for every rung s (the richSize hypothesis is inert; named,
not glossed). The W3 exhibit cannot descend: `probeW3_exhibit_not_supp2` (banked)
is exactly this fact's W3 side. The width-boundary map completes: **w = 2 TRUE,
w = 3 FALSE, and the boundary is a FRAGMENT-level boundary** — at w = 2 the
fragment level and the census-product level AGREE (both dodge-free); at w = 3
they diverge (the banked gap-namers: the witness lives where no certified
census-product scan reaches).

Paper-verification numbers (all PowerShell brute-forces over the literal Lean data):
| check | domain | violations |
|---|---|---|
| gate62_off | all 266 syntactic (wires, tt) gates × 6 sig points | **0** |
| the w = 2 dodge | all triples a≤b≤c over the 34 achievable sigs | **0** |
| decideA (OR-closure ⊆ rest groups) | 34 × 34 group pairs | **0 / 1156** |
| decideB (groups ⊆ kept sigs) | 57 groups × 6747 kept sigs | **0 / 57** |
| full head-level OR coverage | 164 × 164 ordered pairs | **0 / 26896** |
| head-sig group coverage | 164 head sigs | **0 / 164** |

## THE HONEST NAMING (what each staged theorem consumes and does not)

- `gate62_off` — consumes: nothing but the defs and the banked congruence (`B5F.midEvalR_congr`). **Axiom-strict [propext, Quot.sound]** (the audit confirms). Does NOT consume: any census, any scan, any lift.
- `datumW2_all_rungs` / `datumW2` — consumes: gate62_off + the banked labels (certLab6_at, p6_off) + the banked fragment step (`certInvAC0_extend_frag` — for the Route B corollary only). **Certified norm** (the choice rides the Block5q closure — named, legitimate). Does NOT consume: WindowLift, ProdDodgeFree, censusClass6, restClass6s2, any scan. The richSize hypothesis is carried and INERT.
- `routeB_win6_s2_uncond` / `trackInvAC0_win6_s2_uncond` — the (6,2) window's Route B closes from hcert1 alone. **The window lifts hlift1/hlift2 are consumed NOWHERE at this window** — the record's honest-load naming is resolved here, not glossed.
- `gateSig6_complete` — the gate half of the lift made unconditional for arbitrary ≤2-wire width-6 gates (census6_fun_complete + the domain-membership helpers + the two-wire order-swap). 64-input functional, per gate.
- `restSigCov62` — the rest half at the SIX signature points only: decideA (1156 group-pair ORs) + decideB (57 kept-index searches, one bounded decide each, memory-safe) + the banked head coverage. **NOT the 64-input OR-pair coverage** — named, not staged, unconsumed.
- `pairSig62_transfer` / `datumW2_via_transfer` — the exercise itself: a richSize-2 fragment pair's six sig rows EQUAL a census product's; the banked kernel-checked product datum carries it; the fragment pair errs at p6. **Cross-check**: two independent routes agree on the datum.

## THE TEN MOVES (the run's trace)

1. **Read the record** (runs 698/728/730/731/734/740) — the exercise's shape and the W2 gate's open-gate status.
2. **Read the materials** — B5QFalsifierW3 (ProbeW3/DatumW2/FalsifierW3), B5QProbeW3Run (the W3 exhibit), Block5q (WindowLift/MisclassAtPF/the window machinery), B5QS2PortE/A (the sig bridges), B5QUcertLarge (the hazard list).
3. **Decide on paper FIRST** — the projection analysis: the collision table, the exhaustive brute-forces (all six checks green, the table above).
4. **Choose the route** — the projection route for the datum (tiny kernel cost, no scan); the sig-level transfer as the exercise's own instrument, cross-checking.
5. **Stage** — six files, imports first, maxHeartbeats 100000000 + maxRecDepth 5000000, every cited lemma grep-verified in a landed module, no in-flight imports (Datum8s2Prep/BaseC/Datum8s2 avoided; Scan8s2Outer untouched).
6. **Probe-compile the smallest file** (one slot free, unique log wl_gate62.log) — then the chain in dependency order, one file per run.
7. **Chunk before the first compile** — decideB as 57 per-group bounded decides inside one file (each O(6747) via the idxZip walk — no deep decide, no 6747² getD-walking); decideA as 1156 per-goal decides — the memory wall never touched.
8. **Fix mechanically** — 12 round-trips, each a named hazard (below).
9. **Audit the axioms** — #print axioms on every new theorem: strict where claimed, certified norm elsewhere, no sorryAx anywhere.
10. **Report** — this ruling; the record itself is NOT written (per the directive).

## THE BANKED HAZARDS (new, this run)

- `interval_cases` substitutes the variable but script-level wire-list literals (`[w]`, `[w1, w2]`) still elaborate the ORIGINAL variable → type mismatches against the substituted hypotheses. **Law: move the interval_cases INTO an isolated helper lemma; the main proof references only stable names.**
- Tactic failures inside TERM-LEVEL `fun i hi => by ...` arguments LEAK their errors even when the outer `first` recovers. **Law: no first-chains whose arms can fail inside term elaboration; dispatch by a decide-checked table function instead** (coll61/coll62).
- The bit-level vs ROW-level collision distinction: `midEvalR_congr` consumes BIT-agreement on the wire set; a row-level collision (patIdx equality) is NOT sufficient (the {2,0} case: same row via (b2,b0) = (0,1) both, but the wire-2 bits differ). The table was recomputed at the bit level — one collider per wire SET, order-independent.
- `evalRich (Ac0Rich.mk [r1, r2]) a = (f r1 || f r2)` is NOT rfl: the `|| false` at the list's end is stuck casework under a variable. **Law: `simp [evalRich_mk]`, never `show ... from rfl`, for the any-decomposition.**
- `obtain ⟨ws, tt, htab, hnd⟩ := g` leaves htab REDUCED (the field's type is stated in its own binders) but hsupp/hwid in the mk-projection form — asymmetric reduction; plan the rewrites per hypothesis.
- v4.36 API drift confirmed twice more: `List.mem_cons_self` takes NO explicit args; `List.any_eq_false`'s RHS is the negation-of-true form (wrap with a value-form helper, `anyFalse_val`, axiom-free).
- `∃ j < len, P j` goals take the anonymous-constructor witness, not a direct body term (`exact ⟨0, by simp, hc⟩`, not `exact hc`).

## THE DELIVERABLES (the file list — all compiled exit 0, oleans landed)

| file | size | role | decides |
|---|---|---|---|
| `LeanReceipts/B5QW2Gate62.lean` | 8.4 KB | the w = 2 projection kernel (gate62_off) | 36 + 6 tiny (interval_cases tables) |
| `LeanReceipts/B5QDatumW2Run.lean` | 10.9 KB | the datum + the falsifier's negative + Route B uncond + the width-boundary map | 1 trivial (p6 membership) |
| `LeanReceipts/B5QWL62Mach.lean` | 10.5 KB | the transfer's gate half (gateSig6_complete) + the domain helpers + the swap | 266 + 240 + 36 membership decides (bounded) |
| `LeanReceipts/B5QWL62RestCov.lean` | 6.9 KB | the rest half at the sig level (decideA + decideB + restSigCov62) | 1156 + 57 + 2, bounded each |
| `LeanReceipts/B5QWL62Main.lean` | 10.4 KB | the pair-sig transfer + datumW2_via_transfer (the exercise) | none |
| `LeanReceipts/B5QDatumW2Ax.lean` | 1.6 KB | the axiom audit + w2_campaign_verdict | none |

Unique logs: wl_gate62.log, wl_datumw2.log, wl_wl62mach.log, wl_wl62restcov.log, wl_wl62main.log, wl_ax.log.

## THE DECIDE-COST MAP (as staged, as run)

- B5QW2Gate62: interval_cases walks (6 + 36 goals) with per-goal trivial decides — seconds.
- B5QDatumW2Run: one trivial membership decide — seconds.
- B5QWL62Mach: the syntDom6 membership helpers (240 decide-cases) + the coll-table decides — 20 s.
- B5QWL62RestCov: decideA = 1156 goals × (zipOr6 + 57-entry membership scan ≈ 400 steps) ≈ 460k primitive steps; decideB = 57 × (idxZip build + any walk ≈ 15k steps) ≈ 850k — total under a minute of kernel, memory flat (57 sequential bounded decides, no deep decide — the chunk law honored by construction).
- B5QWL62Main / B5QDatumW2Ax: no decides — lemma composition.

## THE MUST-RUN LIST

**EMPTY.** Every staged file already ran to exit 0 during this campaign (the probe discipline was honored: one slot, sequential, unique logs). The six oleans are landed in `.lake/build/lib/lean/LeanReceipts/`. A future session may want:
- `lake build LeanReceipts.B5QDatumW2Ax` (the audit re-run) — optional, already green;
- the 8-window falsifier probes (w = 2/3 at n = 8) — OUT OF SCOPE here (the 8-windows keep their banked group-level negatives; their fragment-level form is the next boundary probe, not this rung).

## THE HONEST-RECORD LAWS (recited, honored)

- No P = NP and no P ≠ NP claim is made or implied anywhere in this campaign; the falsifier's negative is a filter; the granularity law holds (the width boundary is banked at the (6,2) window's fragment level, never as a uniform claim); the window-lift transfer is PRECISELY named — the sig-level exercise is complete, the 64-input rest half is named-and-unconsumed, and nothing downstream may cite this campaign as the transfer's 64-input form.
- The circle is unchanged. Toy-and-filter work only. NO P VS NP CLAIM anywhere.
