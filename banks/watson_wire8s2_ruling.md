# WATSON WIRING RULING — the 8s2 window's wiring (the corrected scan consumed, zero landed-module variance)

Scope: read-only design pass on the landed tree (`decode\LeanReceipts`), zero-compile
(4 `lean` processes were live at ruling time — the mint's BaseC chunk chain mid-build:
`BaseCR1d1`/`BaseCR1d2`/`BaseCC`/`BaseC` have no `.olean` yet). NO P = NP claim and
NO P ≠ NP claim anywhere in this ruling or in the plan it rules on. Every schema,
predicate and datum below is a filter on the receipts and the rows, never a claim
about SAT or circuits.

```
DECIDES:     if the mint chain lands green (BaseCC/BaseC/B5QS2Datum8s2 exit 0) -> write the
             port module (new, in-flight) and feed B5Q.ProdDodgeFree8s2_proof into the three
             8s2 receipts as the hprod2 supply, window lifts staying hypothesis-form;
             if the mint chain fails -> the 8s2 receipts stay hypothesis-form exactly as
             banked (the datum remains a named load), and no fallback to the landed
             tautological scanPred8s2 is permitted in any branch. A = B only in the
             sense that neither branch touches a landed module; the port is written
             only on the green branch, so the branches differ -> the pass was worth it.
HOURS:       port write + elaboration: minutes (four one-line proofs + docstring + axiom
             audit), gated on the mint chain's pending decides (the banked mint profile
             ~30 min; the chunk chain's remaining time is the finish campaign's own
             in-flight spend, already running, not new). Held apart: this wiring proves
             WIRING (the datum reaches the receipts), never capability; the capability
             content is the mint's own 298 decides, judged there.
PRIOR CASE:  the 6s2 wiring, landed this same morning: B5QS2PortE.lean (datum port)
             rebuilt 7:18:09 AM, Block5q.olean rebuilt 7:19:37 AM — the wiring edit's
             re-verify cost was a Block5q rebuild on the order of ~90 s after the port,
             exit 0; the whole-tree replay wl_ax.log (6603 jobs incl. Block5q at job
             6574) completed clean 5:19 PM. Prior FAILURE shape: Run 753's tautology
             catch (probe82_tauto.log: scanPred8s2_tauto for all hs rs; the landed
             8s2 scan's predicate was a slot collision) — the corrected apparatus
             landed twice clean afterwards (Fixed2 evals in probe82_f2*.log).
ANALOGUE:    a notary releasing a sealed table to a clerk's ledger through a bonded
             courier: the mint is the notary (its 298 decides are the seal, kernel-
             checked), the port is the courier (carries the sealed datum, adds no
             content), Block5q is the clerk (its ledger text is untouched and its
             already-signed entries stay valid). No courier needed where the clerk
             already holds the seal — the 6s2 window, where the port sits UNDER
             Block5q (PortE imports Block5qBase, not Block5q) because the 6s2 datum
             re-derives over Block5qBase defs alone; the 8s2 datum cannot, because it
             unfolds Block5q's own ProdDodgeFree8s2 def, so its courier must sit ABOVE.
LIMIT:       flat. One new module; no landed module's closure grows; the only coupling
             is port -> {Block5q, mint}. At a million receipts the cost is one import
             edge; each future window repeats the same bounded shape (its own scan
             decides + its own port), nothing accumulates across windows.
```

---

## 1. The 8s2 window's honest composition shape

### What Block5q's 8s2 content is (landed, `LeanReceipts\LeanReceipts\Block5q.lean`)

The datum, hypothesis-form at the def (Block5q.lean:424-425):

```lean
def ProdDodgeFree8s2 : Prop :=
  ProdDodgeFree cert8s2 2 p8 censusClass8 restClass8s2
```

The consumers (Block5q.lean:559-589), all hypothesis-form — `hprod2 : ProdDodgeFree8s2`
is carried as an antecedent and NEVER discharged inside Block5q:

- `misclassAtPF_vacuous_win8s2 (hprod2) (hlift2 : WindowLift cert8s2 2 2 8 censusClass8 restClass8s2) : MisclassAtPF cert8s2 2 2 8 p8` (566-572) — its body is the general,
  name-agnostic datum-consumption lemma `misclassPF_of_padded_datum` (186-251) with the
  c0gate8 padding; the "vacuous" in its name records the earlier plan's route, not a
  property of the lemma.
- `routeB_win8_s2 (hcert2 : B5F.CertInvAC0 2 2 8 cert8s2) (hprod2) (hlift2) : B5F.CertInvAC0 3 2 8 (cert8s2 ++ [p8])` (579-584) via `routeB_window_step` (367-375).
- `trackInvAC0_win8_s2 … : TrackInvAC0 3` (586-589).

In-tree consumers of these receipts: NONE apply them. `ProbeAxioms.lean:20` only prints
`#print axioms routeB_win8_s2` (an audit, not a call site); `ProbeQ_marked*.lean` /
`ProbeQ_prof.lean` are self-contained Block5q snapshots, not consumers. So for 8s2
**there is no existing discharge site** — the supply must CREATE the call site, exactly
as the task anticipated ("which may not exist for 8s2").

### The 6s2 wiring pattern (the template)

- `B5QS2PortE.lean` proves `prodDodgeFree6s2_eval` (PortE:95-104) at the eval level —
  statement-for-statement the unrolled `ProdDodgeFree6s2` — from the group scan +
  coverage tables + the sig bridges (`compat6_bridge`, `pFire6_bridge`).
- Block5q.lean:7 imports PortE, and the `_full` receipt pair consumes it at the call
  sites: `misclassAtPF_win6s2` (510-513), `routeB_win6_s2_full` (515-519),
  `trackInvAC0_win6_s2_full` (521-524). The window lifts `hlift1`/`hlift2` REMAIN
  hypotheses there — the port discharged only the product datum.
- Import geometry that makes this legal: PortE sits BELOW Block5q (it imports
  Block5qBase, not Block5q) because the 6s2 datum is stated over Block5qBase's defs.

### The mint (`B5QS2Datum8s2.lean`, READ ONLY, in-flight — no .olean yet)

What `ProdDodgeFree8s2_proof` composes FROM (B5QS2Datum8s2.lean:2236-2250):

1. **The mint-BaseC's corrected tables** — `compat15fast` / `pFire15` / `scanPred8s2p`
   defined in `B5QS2Datum8s2BaseC.lean:36-60`, byte-identical to the mint-Prep's
   (`B5QS2Datum8s2Prep.lean:25-49`): compatibility over slots **0..14** (the fifteen
   cert points, hardcoded getD, no idxOf), p-fire read at **slot 15** (the p8 OR-slot).
   This is the corrected reading; the tautological defs (`compatS8`/`pFireS8`/
   `scanPred8s2`, B5QS2Scan8s2Fixed.lean:23-44) appear NOWHERE in the mint, the Prep,
   or BaseC (verified by grep — the only hits for those names are the Fixed family,
   the tauto probe, and Fixed2's explanatory comments).
2. **The banked deduped row bank** — `restRows8s2D` (the literal in
   `B5QS2Datum8s2BaseCLit.lean:88832`), kernel-checked against the row algebra by
   `restRows8s2D_eq : orPairs8s2.eraseDups = restRows8s2D` (`B5QS2Datum8s2BaseCC.lean:987`,
   chunked decides; no decide touches a whole list — BaseC.lean:18-19's stated law).
3. **The row algebra** — `censusRow8s2` / `sigRow8s2` / `orPairs8s2` /
   `sigRow8s2_restOf` (`B5QRowAlgebra.lean:17-39`), landed.
4. **The coverage** — the 298 per-head decides `scanInner8s2p_per_0.._297`
   (`restRows8s2D.all (scanPred8s2p (censusRow8s2 (atG censusClass8 i))) = true`,
   mint:138-1923) and the dispatch `scanInner_of_mem` (mint:1926-2229).
5. **The bridges** — `compat15_bridge` (mint:79-95: `defeats3 cert8s2 (pairCirc g rest)`
   ⟹ the rows are 15-point compatible, via the slot lemmas + `certLab8s2_at`),
   `mem_restClass8s2` (99-106), `restRow_mem` (112-122: the member's sig row is in the
   bank, through `restRows8s2D_eq` + orPairs8s2's flatMap), `pFire_of_compat`
   (126-134: the scan's extraction — compatible ⟹ slot-15 fire).
6. **Block5q's own def** — the mint imports Block5q (mint:7) and unfolds
   `ProdDodgeFree8s2 ProdDodgeFree` (2237), then closes with the slot lemmas
   (`censusRow_getD_p8`, `sigRow_getD_p8`) and `p8_off` (`Block5qBase.lean:1892`).

**Does the final theorem's shape match Block5q's def exactly? YES.**
`ProdDodgeFree8s2_proof : ProdDodgeFree8s2` (mint:2236) is the very Prop defined at
Block5q.lean:424-425 — same cert, same rung, same entering point, same census head
class, same rest class, same four antecedents (membership × 2, `richSize rest = 2`,
`defeats3`). It plugs into every `hprod2` antecedent with zero bridging.

### The mint-Prep's export surface (`B5QS2Datum8s2Prep.lean`, landed 3:24 PM olean, imported by nothing)

`compat15fast` / `pFire15` / `scanPred8s2p` (25-49) + `restRows8s2DL` (the 1720-row
local literal, 55-1776) + the slot lemmas (1781-1825) + `compat15_bridge` (1829-1845) +
`mem_restClass8s2` (1849-1856) + `pFire_of_compat` (1860-1868) + the same 298 per-head
decides over `restRows8s2DL` (1872-3656) + `scanInner_of_mem` (3660-3962). It STOPS at
the dispatch — it does not prove the datum. It is the banked record of the corrected
apparatus and the byte-verbatim source of the row bank; the mint's chain (BaseCLit →
BaseC0 → BaseCR1/b/c/d1/d2/R2 → BaseCC → BaseC) re-lands the bank composed with the
kernel check `restRows8s2D_eq`. CLEAN: zero usage of the tautological defs.

**Composition verdict:** the mint supplies Block5q's datum directly. Nothing else is
missing — the receipts' remaining antecedents (`hcert2`, `hlift2`) are the banked named
loads and stay hypotheses, exactly as in the 6s2 `_full` receipts.

---

## 2. The exact wiring edit list

**A Block5q.lean EDIT IS NOT NEEDED — and would be WRONG twice over:**

1. **Cycle:** the mint imports Block5q (mint:7). Any Block5q import of the mint (or of
   any module above it) is a circular import. The 6s2 pattern cannot be replicated
   underneath Block5q for 8s2, because the 8s2 datum unfolds Block5q's own def — the
   supply cannot sit below, so it must sit above.
2. **Two-writers law:** Block5q is owned by the main session; the mint by the finish
   campaign. The supply module is new and owned by the finish campaign alongside the
   mint.

**THE EDIT LIST (least variance):**

| # | File | Change | Re-verify scope |
|---|------|--------|-----------------|
| 1 | `LeanReceipts\LeanReceipts\B5QS2Datum8s2Port.lean` (NEW, in-flight) | imports `LeanReceipts.Block5q` + `LeanReceipts.B5QS2Datum8s2`; honest docstring; `theorem datum8s2_port : ProdDodgeFree8s2 := B5Q.ProdDodgeFree8s2_proof` (alias); the `_full` receipt pair mirroring Block5q:508-524 exactly — `misclassAtPF_win8s2 (hlift2) : MisclassAtPF cert8s2 2 2 8 p8 := misclassAtPF_vacuous_win8s2 ProdDodgeFree8s2_proof hlift2`, `routeB_win8_s2_full (hcert2) (hlift2) : B5F.CertInvAC0 3 2 8 (cert8s2 ++ [p8]) := routeB_win8_s2 hcert2 ProdDodgeFree8s2_proof hlift2`, `trackInvAC0_win8_s2_full (hcert2) (hlift2) : TrackInvAC0 3 := ⟨2, 8, cert8s2 ++ [p8], routeB_win8_s2_full hcert2 hlift2⟩`; `#print axioms` audit of all three | the port's own elaboration (four one-line proofs — minutes), gated on the mint chain landing; first-time build of the mint is the finish campaign's existing in-flight spend |
| 2 | Block5q.lean | **NO EDIT** | **ZERO re-verify** — its .olean (built 7:19:37 AM today, current) stays valid |
| 3 | B5QS2Datum8s2.lean, B5QS2Datum8s2Prep.lean, B5QS2Scan8s2Fixed*.lean, B5QProbe82Tauto.lean | **NO EDIT** | zero; the tautology stays banked as the record |

Honesty notes for the port's docstring (to be written into the module, not into any
landed file):

- The supplied datum is the CORRECTED-scan datum (compat slots 0..14 ∥ p-fire slot 15,
  via the mint's per-head decides over the kernel-checked 1720-row dedup); the landed
  tautological `scanPred8s2` is never referenced — indeed it is not even in the port's
  transitive import closure (mint → B5QS2Scan8s2 → Coverage8s2/Block5qBase/…; Block5q →
  PortE → PortA; neither path reaches B5QS2Scan8s2Fixed). The re-point law is satisfied
  structurally, not just by discipline.
- The landed name `misclassAtPF_vacuous_win8s2` stays (landed file, untouched); its
  body is the name-agnostic `misclassPF_of_padded_datum`, so feeding it the corrected
  datum is honest. The port's own `misclassAtPF_win8s2` carries the honest name.
- The port UPGRADES the named load `ProdDodgeFree8s2` (Block5q's ledger, :683-688,
  lists it as carried provenance "never claimed as theorems") to a proven supply — the
  same move the 6s2 wiring made for `ProdDodgeFree6s2`. Block5q's ledger text remains
  true of Block5q itself (its receipts there are hypothesis-form); the port's ledger
  states the upgrade for the port's receipts. `ProdDodgeFree6s3` / `ProdDodgeFree8s3`
  stay named loads (out of scope, different windows).
- The window lift `hlift2` is NOT discharged by this wiring — it remains the named,
  non-kernel-checked load, exactly as in every 6s2 and 8s3 receipt.

---

## 3. The vacuity question — what the datum's honest content is

**Two candidate routes for `ProdDodgeFree8s2`:**

- **The vacuity route** (the earlier banked map, named in Block5q:559-565 and in the
  receipt's name): the cert-correct class at (8,2) is EMPTY (`F8s2idx = []`, the
  emitted (F)-class empty; the generator's exact enumeration). What it proves: the
  datum holds vacuously — a ∀-statement over an empty witness class. It supplies
  `MisclassAtPF` only through the lift lemma and carries ZERO content about any actual
  pair.
- **The corrected-scan route** (the GENUINE reading, banked twice): `grpScan8s2_fixed2
  = true` (`B5QS2Scan8s2Fixed2.lean:57-64`; the native evals in probe82_f2c0/c1.log:
  scan true, failing heads `[]`, the predicate REJECTS a pair — `false` at Fixed2:71 —
  so it is not a tautology; 154 head groups × 88804 rest groups), i.e. NO
  15-point-compatible slot-15-silent pair exists in the landed groups' product.

**What each route proves about `ProdDodgeFree8s2`:** both routes conclude the same Prop
(the one at Block5q:424-425), so Block5q's receipts consume them identically — the
difference is entirely in the receipt's honesty ledger. The vacuity route's proof would
bottom in the emptiness enumeration; the corrected route's proof has per-pair content.

**Which route does the mint's proof actually implement? THE CORRECTED-SCAN ROUTE.**
The proof body (mint:2236-2250) never uses emptiness: it takes an ARBITRARY
cert-correct pair (g, rest), bridges cert-correctness to 15-slot compatibility
(`compat15_bridge`), extracts the slot-15 fire from the scan (`pFire_of_compat` over
`scanInner_of_mem` + `restRow_mem`), and concludes
`evalRich (pairCirc g rest) p8 = true ≠ false = satOfBits p8`. Every cert-correct
census-product pair FIRES at p8 — dodge = 0 at the census product, per pair,
independently of whether any cert-correct pair exists. The mint's header phrase "THE
VACUITY ROUTE LANDED" (:9, and the :2231-2235 docstring) is a retained label from the
earlier plan; the mint's OWN body text (:16-19) states the corrected reading —
"vacuously where no pair is 15-compatible … non-vacuously where a cert-correct pair
fires at p8. The kernel is the arbiter." The proof is the arbiter's word, and it is the
corrected per-pair bridge.

**The datum's honest content, precisely:** for every `g ∈ censusClass8` and
`rest ∈ restClass8s2` with `richSize rest = 2` and
`B5F.defeats3 cert8s2 (pairCirc g rest)`, `evalRich (pairCirc g rest) p8 ≠ satOfBits p8`
— established via the corrected row-level scan (all 298 head rows against the
kernel-checked 1720-row dedup of orPairs8s2, compatibility on slots 0..14, p-silence
read at slot 15), the rows-are-the-evals slot lemmas, and `p8_off`. The old banked
map's emptiness claim is neither used nor re-claimed here; the tautological landed scan
proves nothing about p8 at all (its slot-8 fire is forced by its own compatibility
check — Run 753's finding).

---

## 4. Blast-radius table

| Edit / event | What re-verifies | Cost (from the banked profile, nothing measured) |
|---|---|---|
| Port module written (plan's edit 1) | the port itself | minutes (four one-line proofs) |
| (gate) mint chain completes | BaseCR1d1, BaseCR1d2, BaseCC, BaseC, then the mint | the chunk chain's remaining decides — already in flight (the live `lean` processes); the mint's own 298 per-head decides ≈ the banked ~30 min profile |
| Block5q.lean — NOT edited | nothing | **zero** (olean current, 7:19:37 AM) |
| Hypothetical Block5q edit (REJECTED) | Block5q rebuild, then every module replaying under it | the 6s2 wiring's own data point: PortE 7:18:09 → Block5q 7:19:37, ~90 s wall clock for Block5q after its port, exit 0 historically; whole-tree replay clean today (wl_ax.log, 6603 jobs, incl. Block5q at job 6574) — paid for nothing by this plan |
| Landed 8s2 scan family (Fixed/Fixed2/Chunks/Outer/Tauto) — NOT edited | nothing | zero; the tautology and the corrected group scan both stay banked records |
| ProbeAxioms.lean — NOT edited | nothing | zero; the port carries its own `#print axioms` audit |

---

## 5. THE DECISION

**The port-supply plan.** Write `B5QS2Datum8s2Port.lean` (new, in-flight, owned by the
finish campaign) importing Block5q + B5QS2Datum8s2, and discharge the `hprod2`
antecedent of the three 8s2 receipts with `B5Q.ProdDodgeFree8s2_proof` at the port's
own `_full` call sites — the 6s2 pattern's shape, moved above Block5q because the 8s2
datum unfolds Block5q's def. Zero landed modules change; Block5q's re-verify is zero;
the two-writers law is respected; the corrected predicate is consumed (it arrives only
through the mint's per-head decides over the corrected `scanPred8s2p`); the landed
tautological `scanPred8s2` is never fed (it is not even in the port's transitive
imports); the window lifts stay hypotheses; the honest-composition chain is
mint-BaseC tables + BaseC bank + row algebra + coverage + bridges → the datum → the
receipts. If the mint chain fails, the 8s2 receipts stay hypothesis-form as banked and
no tautological fallback exists in any branch.

The circle is unchanged: toy-and-filter work only; every schema, predicate and datum
above is a filter on the receipts and the rows, never a claim about SAT or circuits.
There is NO P = NP claim and NO P ≠ NP claim of any kind here or downstream.
