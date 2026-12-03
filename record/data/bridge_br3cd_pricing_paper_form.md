# B6 / BR3-c + BR3-d - THE AC0/S2 RUNG'S NEXT INCREMENTS - the paper-form
## pricing the width-unrestricted attacker, the window widening, and the depth-3 invariant side, after BR3-b's landing

**Provenance:** `LeanReceipts/BridgeAc0R.lean` (BR3-b, BANKED, verified exit 0) is the ground
this document prices from: the `MidRich` encoding (the truth-table middle gates), the exact
flattening (`flattenRich_eval`, `flattenRich_length_le`: `(flattenRich n c).length ≤ richSize c * 2 ^ w`),
the transport (`resistsRich_of_resistsC`, the exact-form padding via the inert `junkTerm`),
and the consumptions (`a5_rich_resists` at (1,1) 8, `a5_rich_resists_constGates` at (2,0) 8,
`cert5_rich_resists` at (1,2) 8, `cert5_rich_resists_support1` at (2,1) 8,
`a3set_rich_resists_const` at (1,0) ∀k), with the named remainders RR1-RR3.
`BridgeAc0.lean` (BR3-a) supplies the R1-R5 remainders and the `attack_junk_alive` finding.
`bridge_br3_ac0_rung_paper_form.md` is the rung's original pricing (Route A, the falsifiers
F-BR3-1..4, the support-w fragment). `bridge_circuit_substrate_paper_form.md` §2/§4 supplies
the ladder discipline (S2→S3, never skip a rung) and the barrier rules. `Block5c.lean`
(`CertInvC`, `ResistsC`, `defPairF`, `errsSet`, the step and batch lemmas) and `Block5d.lean`
(`SelC`, the conditional ∀s closure) supply the invariant-side vocabulary BR3-d must mirror.
`d_checker_results.json` supplies the D1/D2/D3 placement data (the depth-conditional D1'
form, the pinFrontier); the sweep data are `rung_n14_results.jsonl` (33 rows, s = 1..32, all
WITNESS), `rung_n16_salvage.json` (s = 14..19, WITNESS, supports printed), `rung_n12_results.jsonl`.
**FILTERS-LEVEL PLAN ONLY. There is NO P = NP claim and NO P != NP claim of any kind here or
downstream; every schema, measure and pipeline below is a FILTER, an instrument for reading
the receipts, never a claim about SAT or circuits. A rung that fails is a banked negative.**

---

## 1. WHERE THE LADDER STANDS

Banked: BR1 (the toy lift, rung one kernel-proven at every width), BR2 (the S0→S1 transport),
BR3-a (the measure decision: the M1-kill, the forcing corollaries, R1-R5), BR3-b (the rich
encoding, the flattening, the transport, the five consumption instances).

**The S2-side resistance EXISTS, but the window is thin.** After BR3-b, a certificate
(resistance at rung s) covers every rich circuit of richSize s with support w and full-width
gates, for exactly the (s, w) with `s * 2^w ≤` the banked fan-in: A5 (banked at exactly 2)
the corners (1, 1) and (2, 0); Cert5 (banked at exactly 5) up to (1, 2), the SUPPORT-2 SINGLE
GATE (the XOR shape), and (2, 1); A3set k (banked at exactly 1, ∀k) the corner (1, 0) at
every width k+4.

The honest reading of the window, and why this is still a real rung: (i) the CLASS widened,
genuinely: a support-2 gate computing XOR is priced at richSize 1, which NO `Ac0Circ3`
statement could price (an XOR is not an AND over literal lists); (ii) the transport is EXACT
(the eval identity is pointwise, the padding is the inert off-width `junkTerm`, no
approximation anywhere); (iii) the receipts consumed are the BANKED ones (Rung2, Rung5,
ReceiptGeneral), so every S2 clause above rests on kernel-checked S0 ground. The remainders
RR1 (duplicate-support reduction), RR2 (the width-restricted attacking side), RR3 (the thin
window) carry forward and are priced in §2.

## 2. THE THREE CANDIDATE INCREMENTS, PRICED

### (a) BR3-c-α: the width-unrestricted attacking side (RR2, plus BR3-a's R3/R4)

The wire→typed normalization of attacking gates. Two sides:

- **The rich side (RR2).** A `MidRich` gate reading a wire i ≥ n evaluates on a width-n input
  with that wire constant `false`. Define `normalizeRich n g`: the live support
  `wires' = g.wires.filter (< n)`, the table restricted to the junk-consistent rows (every
  junk wire's row bit = false; each live row pattern corresponds to EXACTLY one such row).
  Prove `midEvalR g a = midEvalR (normalizeRich n g) a` for `a.length = n` (the
  row-correspondence: `patIdx` over the filtered support vs the full support with the junk
  bits pinned false), the support bound preserved, the Nodup preserved. Then `ResistsRich
  cert s w n` drops its `richWidth n` side condition entirely: every rich circuit normalizes
  to a full-width one at the same richSize and support.
- **The prefix side (R3/R4).** An `Ac0Circ3` middle gate on a width-n input is a full-width-
  or-junk dichotomy: a gate with a `Lit.one` literal past position n is constant-false there
  (the wire reads false, the AND dies); otherwise the gate ≡ its length-n prefix (the tail's
  `any`/`zero` literals are satisfied or inert). This closes R3 (`err_embedDNF_of_resistsC`
  without the width restriction) and R4 (the converse transports at the embedding's sizes,
  both measures, on uniform certificates).

**The junk decision (the increment's one design point).** Bridge's `attack_junk_alive`
finding: typed-inert junk FIRES in the wire reading. The normalization must decide: exclude
junk gates by definition (a width-discipline on the class) or handle them in the transport.
THE HONEST OPTION IS HANDLE IN THE TRANSPORT: a width-discipline would be silent narrowing of
the attacked class (re-opened at every rung, exactly what the substrate discipline forbids),
while the normalization is an eval identity, and the junk gates reduce to constant-false
attackers, which the certificate's ON point already resists for free. The firing-junk exhibit
of `attack_junk_alive` does not survive the normalization: it is a POSITIONAL reading
artifact, and the dichotomy pins every positional gate to a full-width term or constant-false
on width-n inputs. **What it buys:** the transports at general n for the richer classes (the
window→uniform step's first piece: the banked consumptions re-stated width-free, `richWidth`
gone), and R3/R4 closed at the embedding's sizes.

### (b) BR3-c-β: the window widening (RR3)

The banked receipts' fan-in bounds CAP the covered window (A5 at 2, Cert5 at 5, A3set at 1):
widening means NEW S0 receipts at higher s. The sweep data exists:
`rung_n14_results.jsonl` runs s = 1..32, every row WITNESS with ν* = s+1.0 (the τ(14) ≥ 33
datum); the n=16 salvage runs s = 14..19, all WITNESS (ν* = 14.5 at s = 14, then s+1.0),
A-sets of 105..151 points with the supports printed; the n=12 ladder carries 19 rows.

**The Lean formalization pipeline, stated as its shape.** A sweep row's direct form (the
A-set as a `List (List Bool)` literal plus a kernel-checked defeat of EVERY s-term DNF) is
computationally infeasible at n = 16: the term space over 16 wires with s up to 19 is
astronomically large, and `decide` cannot carry it. The honest option is the LP-DUALITY
CERTIFICATE, F_T1_03's packing-mass form. The pipeline's exact shape:

1. The A-set as a `List (List Bool)` literal (uniform at n, `MutuallySep` checked by the kernel).
2. The dual weights: a weight function w over the A-set with total mass W > s. The rows
   already carry `w` maps, and the positive weight lives on a SMALL ON CORE (the rows' `sep`
   lists: 33 weight-1 ON points at the s = 32 rung), so the weight function is a list of
   1.0 entries on the core and 0 elsewhere: finitely explicit data.
3. THE LOAD LEMMA: every term covers weight ≤ 1. The kernel-checkable form: for each pair of
   core points, an explicit OFF WITNESS inside their co-cube (the cube of their agreed
   wires); any term covering both contains that co-cube, hence the OFF point, hence is not
   admissible. Finitely many explicit triples (p, q, o), each checked by per-wire comparison.
4. THE COUNTING LEMMA (generic, proven ONCE, reused at every rung): s terms each covering
   weight ≤ 1 cover mass ≤ s < W, so some ON core point is unfired by the whole s-term DNF:
   that point is the err point, `dnfVal terms a ≠ satOfBits a`.

So a sweep row's `ν* > s` verdict plus its dual weights becomes a Lean-checkable
weak-duality receipt at (n, s): the receipt is the weight list + the pair-witness triples +
the two lemmas, all kernel-checked. Price: one harness run (emit the pair-witness triples as
JSON per rung), then 2-3 Lean sessions for the generic counting lemma and the first rung's
instance (the natural first rung: n = 14, s = 32, the τ(14) ≥ 33 edge; the A-set is 339
points, a large but finite literal).

### (c) BR3-d: the depth-3 invariant side (BR3-a's R5)

The condition-F analogue at S2, with the GADGET = THE MIDDLE GATE. Block5c's `defPairF` is
the pair (t, rest) where the new TERM t label-covers `errsSet rest cert`; the depth-3
analogue `defPairF3` replaces the term by a rich middle gate g of support w, and
`coversE3 g rest cert := ∀ a ∈ errsSet rest cert, midEvalR g a = satOfBits a`. A gate's cover
is a UNION-OF-SUBCUBES (the gate's true rows), not a subcube: the richer cover shape Item 1
of the rung paper-form named. The step-form mirrors `certInvC_extend` verbatim with the
class changed: from `CertInvAC0` (the rich measure) at s, appending a point p with the
condition that no single-gate extension `(g, rest)` defeats the pair at p, to s+1. The
closure packaging mirrors `Block5d.SelC`: `SelAC0` = the ∀-closure of the step's remaining
obligation, HYPOTHESIS never discharged by construction, giving the conditional ∀s closure
of `TrackInvAC0` at the rich measure.

**What the D-checker's data says, and what BR3-d must respect.**
(i) THE DEPTH-CONDITIONAL D1' FORM: the D1 placement datum is not unconditional; per the
k-sweep it FALSIFIES below the rung's depth and HOLDS at k ≥ k0(n, s) (n = 12: s = 2 holds at
k = 2, s = 3 at k = 3, s = 4 at k = 4). The invariant-side condition must be stated
depth-conditionally: a placement lemma holds at depth ≥ the tower tip's depth, never flat.
(ii) THE PINFRONTIER: at the high rungs (n = 12, s = 9 and s = 10) D1 is FALSIFIED at EVERY
sampled k ≤ 5, and the covers' max_pinned_position (11) EXCEEDS the tower's t_max
(2·k_deep = 10): the covers pin wires beyond the tower tip's depth, the named escape shape
any S2 placement condition must dodge, not just subcubes.
(iii) THE PROXY STATUS: D2 is a proxy (the WITNESS resolution computes no cover, the
(F)-pair's actual repairing term is not directly observable in-loop), and the D1/D2/D3
machinery samples loop-generated TERM covers only: NO DEPTH-3 SWEEP ROW EXISTS. The
gate-level cover shapes are unsampled, so `defPairF3`'s condition discharge is exactly the
missing census (Route B's enumerate / dedup / target-check template, BR2's). The tower
extraction's strict common-prefix rule is reported AMBIGUOUS at these certificates
(F-relevant); the usable depth datum is the k-sweep against the deepest ON tower point (tip).

## 3. THE BARRIERS CHECK (the substrate §4 discipline, per increment)

- **Algebrization (the exposure is the LP arm; LP-only receipts above S1 do not bank as
  structural findings).** BR3-c-β's weak-duality pipeline IS EXACTLY the LP arm, stated
  precisely: the solver's `ν* > s` verdict is NOT bankable data (solver-trusted); what banks
  is the EXPLICIT DUAL CERTIFICATE (the weight list, the pair-witness triples, the mass
  arithmetic), each ingredient kernel-checked: the kernel check IS the demediator, converting
  a solver-trusted verdict into a certificate-checkable receipt. With that demediation the
  pipeline's receipts are LEGIT S2 receipts in the packing-mass tier (F_T1_03's shape): the
  duality direction used is certificate-checkable, never solver-trusted. The arm is still
  NAMED and the exposure carried openly: the receipt rests on the LP/packing arm above S1,
  so it banks as an S2 receipt WITH the algebrization flag, and the composite S2 clause
  inherits the arm honestly: the TRANSPORT (`resistsRich_of_resistsC`) is arm-free (class
  inclusion + the eval identity), so the S2 statement is only as structural as the S0
  receipt it consumes. BR3-c-α is arm-free throughout (normalization = eval identities +
  bookkeeping, no LP anywhere). BR3-d is Route-B-shaped by construction (the combinatorial
  forcing carries the load), matching the trackinvc verdict.
- **Natural proofs.** Unchanged by all three: the resistance check is evaluation over
  explicit point sets (H-CONSTR carried), the schema quantifies over explicit circuits and
  explicit certificates, never a property over the function space (the property-drift check
  restated at S2 in the rung paper-form §4 carries verbatim). H-UNIF unchanged: per-n
  nonuniform certificates, no generator, the Kabanets-Cai hinge not triggered.
- **Relativization / Pich-Santhanam.** Not touched, as at the rung paper-form.

## 4. THE RECOMMENDATION

**BR3-c-α banks first: it is the cheapest honest increment.** No new receipt is needed, every
lemma is an eval identity or finite bookkeeping, it is arm-free, and its payoff is structural:
RR2 closes, R3/R4 close, and every banked consumption instance re-states width-free (the
window→uniform step's first piece). BR3-c-β is second (it needs a harness run, large
literals, and carries the named LP-arm flag even demediated). BR3-d is third and deepest
(its step-form is statable now, but its condition's discharge is census-gated and the
census does not exist).

**BR3-c-α's first Lean session attempts, exactly:** (1) `normalizeRich n g` + the eval
identity `midEvalR g a = midEvalR (normalizeRich n g) a` on width-n inputs (the
row-correspondence via the banked `patIdx` machinery); (2)
`resistsRich_of_resistsC_unrestricted`: the transport with the `richWidth n` side condition
dropped; (3) the Ac0Circ3 dichotomy (`midEval g a = termSat (prefix n g) a` or `midEval g a =
false` on width-n inputs) and the two transports closing R3/R4; (4) the banked consumptions
re-stated width-free; (5) NO new receipt, NO new (s, w) corner.

**What each does NOT claim.** BR3-c-α: no new resistance anywhere (the same banked fan-in
bounds, now width-free), nothing past the rich encoding and the embedding sizes, no S3
content. BR3-c-β: no solver output banks; no receipt beyond the explicit dual certificate's
rungs; the LP-arm flag is carried, not discharged. BR3-d: no unconditional step (the
conditional form only, `SelAC0` a named hypothesis exactly as `SelC` is), no depth-3 receipt
until the census exists, no claim that the placement data (a proxy, in-loop sampled) proves
the step's condition. A failed rung is a banked negative, recorded here and in the record
exactly as F1-F6 were.

## 5. THE COST / SESSIONS + THE FALSIFIERS

- **BR3-c-α: 2 sessions.** Session 1: the rich-side normalization + the unrestricted
  transport (the row-correspondence is the risk: `patIdx` under support filtering, the junk
  bits pinned false). Session 2: the prefix-side dichotomy + R3/R4 closed + the width-free
  re-statements. Falsifier F-BR3-c-α-1: a normalized gate whose restricted table disagrees
  with the original on some width-n input (the row correspondence failing), caught by the
  eval identity's proof; instrument failure is checked before math failure (the F2/F5 rule).
- **BR3-c-β: 1 harness run + 2-3 sessions per rung receipt.** The harness emits the
  pair-witness triples; session 1 proves the generic counting lemma (once); sessions 2-3
  state the first instance (n = 14, s = 32) with the A-set literal and the load lemma.
  Falsifier F-BR3-c-β-1: a core pair whose co-cube contains no OFF point (the load lemma
  dying at the chosen rung, the packing bound failing exactly there); a second falsifier is
  the literal transcription (a point mistyped), caught by `MutuallySep`'s kernel check.
- **BR3-d: 2-3 sessions to state, open-ended to discharge.** Session 1: `errsSet3`,
  `coversE3`, `defPairF3`, the step lemma `certInvAC0_extend` at the rich measure; session 2:
  `SelAC0` + the conditional ∀s closure (the `Block5d` packaging verbatim); session 3: the
  depth-conditional placement statement D1' transcribed from the checker data (stated, never
  claimed). Falsifier F-BR3-d-1 (the H-TRANS falsifier at depth 3): a single rich middle
  gate of support w covering an errs-set that NO term covers, at a window where the DNF
  receipt stands (the cover-shape escape realized); a second falsifier: a placement row
  contradicting the depth-conditional D1' threshold k0(n, s) read off the checker.

*The circle is unchanged. Toy-and-filter work only; every measure, schema, pipeline and
placement datum above is a FILTER on the receipts, never a claim about SAT or circuits.*
