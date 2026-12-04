"""truth_table.html (the per-k trichotomy data as a styled document) and index.html (the hub)."""
from pathlib import Path
import sys
sys.path.insert(0, '.')
from convert_docs import nav, TEMPLATE, md_to_html

tt = Path('TETHER_contact_object_truth_table.txt').read_text(encoding='utf-8', errors='replace')

intro = """
<h1>The Contact Object Truth Table</h1>
<p>The record's contact object (the small SAT_n encoding with DNF proxy circuits) reduces the
question to a per-k trichotomy. For each problem size k exactly one of three worlds holds, and
the two terminal worlds are the two receipts. This page holds the measured table; the argument
lives in the <a href="record.html">derivation record</a>.</p>
<ul>
<li><strong>WITNESS</strong>: an antichecker set exists at this size and is printable. The rung
receipts live here (n = 8, 10, 12).</li>
<li><strong>GAP</strong>: the set exists but no efficient procedure prints it. This is the
standing cell of the main question.</li>
<li><strong>COLLAPSE</strong>: a small DNF/circuit classifies every input correctly, so no
antichecker exists at this size. n = 7 is the certified example.</li>
</ul>
"""

body = intro + md_to_html(tt)
Path('truth_table.html').write_text(
    TEMPLATE.format(title='The Truth Table - PvNP Lean', nav=nav('truth'), body=body),
    encoding='utf-8')
print('truth_table.html written')

HUB = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>PvNP Lean - the receipt layer</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet">
<link rel="stylesheet" href="assets/pvnp.css">
</head>
<body>
{nav}
<div class="pvnp-hub">
  <div class="hub-inner">
    <h1>PvNP Lean</h1>
    <p class="hub-sub">The receipt layer of the tether record: a ladder of small statements about SAT and DNF proxy circuits, each either machine-checked in Lean 4 or explicitly priced. 558 stamped runs. Nothing here claims P = NP either way.</p>
    <div class="grid">
      <a class="card" href="why.html">
        <h2><span class="tag doc">Why</span> Why This Program Exists</h2>
        <p>The deep why: the toy ladder instead of direct attacks, the machine-checked receipts, the circling discipline, and the part that is just true.</p>
      </a>

      <a class="card" href="receipts.html">
        <h2><span class="tag doc">Lean</span> The Receipts</h2>
        <p>Eight kernel-certified receipts and what each one says. The claimed-not-proven frontier is visible by design in Challenge.lean.</p>
      </a>

      <a class="card" href="record.html">
        <h2><span class="tag doc">Record</span> The Derivation Record</h2>
        <p>All stamped runs: what was found, what was wrong, what would reverse it. Runs 106-558 plus the early lineage.</p>
      </a>

      <a class="card" href="census.html">
        <h2><span class="tag doc">Census</span> Theorem Classes</h2>
        <p>The class and rank census over the traversed literature, with the per-run addenda.</p>
      </a>

      <a class="card" href="problem_space_graph.html">
        <h2><span class="tag map">Map</span> Problem Space Graph</h2>
        <p>The L0-L5 map of the literature: frames, the surviving shape, the eight inclusion rules, the excluded routes, and the import ledger with provenance.</p>
      </a>

      <a class="card" href="p_np_venn.html">
        <h2><span class="tag map">Map</span> P / NP Venn</h2>
        <p>The grounded Euler-Venn map of the problem space: what is known, what is conditional, what is located, what is unentered.</p>
      </a>

      <a class="card" href="proto_instrument.html">
        <h2><span class="tag map">Map</span> Proto Instrument</h2>
        <p>Operations on an already-registered failing residual: the instrument view of the open edge.</p>
      </a>

      <a class="card" href="truth_table.html">
        <h2><span class="tag data">Data</span> The Truth Table</h2>
        <p>The per-k trichotomy: WITNESS, GAP, COLLAPSE. The two leaves are the two receipts; GAP is where we stand.</p>
      </a>

      <a class="card" href="reversers.html">
        <h2><span class="tag data">Data</span> Reversers and Flags</h2>
        <p>The downgrade discipline: conditional implications, agent true-flags, analogies and convergence are filters, never receipts.</p>
      </a>

      <a class="card" href="corrected_chain.html">
        <h2><span class="tag doc">Chain</span> The Corrected Invariant Chain</h2>
        <p>The session's consolidation paper-form: the TrackInv refutation, the corrected invariant TrackInvC, the step, the conditional closure, the Route B scaffold, the three kernel-refutations, the bridge's rungs, and the honest open map.</p>
      </a>

      <a class="card" href="trackinvc_step.html">
        <h2><span class="tag doc">Paper</span> The TrackInvC Step Argument</h2>
        <p>The corrected invariant's step from rung s to rung s+1: the condition-F biconditional, Route A vs Route B, the tower + OFF-ball, the falsifiers F1-F6.</p>
      </a>

      <a class="card" href="bridge_circuit_substrate.html">
        <h2><span class="tag doc">Paper</span> The Circuit Substrate Bridge</h2>
        <p>The substrate ladder S0 to S3, the lift mechanism with the named hypotheses H-ENC / H-TRANS / H-UNIF / H-CONSTR, the barriers policing, and the receipt ladder BR1-BR5.</p>
      </a>

      <a class="card" href="bridge_br3_ac0_rung.html">
        <h2><span class="tag doc">Paper</span> The BR3 AC0 Rung Pricing</h2>
        <p>S1 to S2 priced before any Lean work: the M1 catastrophe, the gate-count measure, the support-w fragment's exact s*2^w price, and the falsifiers F-BR3-1..4.</p>
      </a>

      <a class="card" href="bridge_br3cd_pricing.html">
        <h2><span class="tag doc">Paper</span> The BR3-c/d Pricing</h2>
        <p>B6: the rung's next increments priced after BR3-b - the width-unrestricted attacker BR3-c-alpha, the window-widening weak-duality pipeline BR3-c-beta, the depth-3 invariant side BR3-d, and the falsifiers for each.</p>
      </a>

      <a class="card" href="bridge_s3_pricing.html">
        <h2><span class="tag doc">Paper</span> The S3 Pricing</h2>
        <p>B6/S3: the crossing's map - the class gap at the general De Morgan DAG (unbounded composition depth, shared fan-out, the first gate-wire), the three routes priced (A the flattening's exponential blow-up, B the direct antichecker, C the rung-by-rung ladder), the barriers sharpened for S3, and the incremental receipt ladder S3-D1/D2/D3.</p>
      </a>

      <a class="card" href="bridge_s3d3_cut_topology.html">
        <h2><span class="tag doc">Paper</span> The Cut/Topology Pricing</h2>
        <p>B6/S3-D3: the cut/topology side's pricing - per the DAG census the sharing's power is TOPOLOGICAL, not functional (the ref is a pure alias, every strict-shared structure functionally absorbed, zero cover savings in all 18 rungs), so the pricing goes to the wiring: the reachability predicate ReachDag, the repaired cut condition-F's candidate forms, the budgeted sizes and the composed-size measure, with the honest boundary stated (the unbudgeted forms coincide with the OR-census).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/BridgeUnrestricted.lean">
        <h2><span class="tag doc">Lean</span> BridgeUnrestricted - BR3-c-alpha</h2>
        <p>The width-unrestricted attacking side banked: the junk-zero normalization (normRow, the eval identity from patIdx's actual semantics), the transport with the richWidth side condition dropped, and the Ac0Circ3 full-width-or-junk dichotomy closing R3/R4.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/WeakDual.lean">
        <h2><span class="tag doc">Lean</span> WeakDual - The Counting Lemma</h2>
        <p>The weak-duality pipeline's reusable core, proven once and reused at every rung: the certificate shape, the resistance-clause admissibility, the pairwise OFF witnesses into the load bound, and the generic counting lemma (s terms cover mass at most s &lt; W, so an ON core point is unfired).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/ReceiptTau14.lean">
        <h2><span class="tag doc">Lean</span> ReceiptTau14 - The First Pipeline Instance</h2>
        <p>The window-widening receipt at the tau(14) edge, kernel-checked end to end from the harness bank (the 33-point core, the 528 pair-witness triples, mass 33 by decide): every 32-term DNF errs on the 339-point A-set - the tau(14) &gt;= 33 edge now a Lean receipt - riding the transport to the S2 side at all five exact corners s*2^w = 32. No solver-trusted numbers anywhere.</p>
      </a>

      <a class="card" href="record.html">
        <h2><span class="tag doc">Lean</span> The Class Proof - Three Windows</h2>
        <p>The weak-duality pipeline's receipt class, banked at three windows: tau(14) &gt;= 33 (ReceiptTau14, the all-1 dual), tau(12) &gt;= 10 (ReceiptTau12's s=9 rung, mass 10 &gt; 9) and tau(10) &gt;= 13 (ReceiptTau10's s=12 rung, mass 25 &gt; 2*12) - each carrying the polarity glue `err_unconditional_of`, riding WeakDual's counting core and WeakDualExt's scaled extension (the fractional duals scaled x2 integral), zero sorries, every number kernel-checked from the harness bank.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/ReceiptTau12.lean">
        <h2><span class="tag doc">Lean</span> ReceiptTau12 - The n=12 Window</h2>
        <p>Both n=12 rungs banked: the s=9 rung (the all-1 dual, 45/45 pair witnesses, mass 10 &gt; 9 - every 9-term DNF errs, tau(12) &gt;= 10) and the s=10 rung (the FRACTIONAL dual nu* = 10.5, scaled x2 integral, the load bound &lt;= 2 carried by the 68/68 heavy-pair + 10/10 light-triple witnesses, mass 21 &gt; 2*10 - tau(12) &gt;= 11), with the brute-force 3^12 cross-check agreeing. Zero sorries.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/ReceiptTau10.lean">
        <h2><span class="tag doc">Lean</span> ReceiptTau10 - The n=10 Window</h2>
        <p>The n=10 ladder's receipt at the s=12 rung: the FRACTIONAL dual nu* = 12.5, scaled x2 integral (weights 1 and 2), the pairwise hypothesis incomplete over the full core (141/153 - the F-datum pairs exhibited) so the load bound &lt;= 2 rides the 98/98 heavy-pair witnesses plus the 165/165 light-triple Btwn3 witnesses - every 12-term DNF errs on the 90-point A-set, tau(10) &gt;= 13, the 3^10 brute-force agreeing. Zero sorries.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data">
        <h2><span class="tag data">Data</span> The Instrument and Data Banks</h2>
        <p>The harness banks behind the new receipts and rungs: weak_dual_pairs_n10/12/14.json (the dual-window sweeps), d_checker_results.json (the D1/D2/D3 depth-conditional verdicts), d16_analyzer_results.json (the n=16 A-set analyzer), antimult_check.json (the non-vacuity fork), tau_lit_census_rerun.json, pairing_graph_n12s10.json (the (12,10) pairing graph), s2_sweep_results.json (the S2 census: 6 runs at n = 6/8, all WITNESS, the flatten-shadow check clean), s2_placement.json (the placement analysis: the escape at n = 8, P = 7 &gt; 6), s2_pairwise.json (the S2 per-pair witness check: FAILS at every falsified rung - the head's own form kills the escape gate), s2_trajectory.json (the A-set evolution mined: +1 per step, the Hamming-1 expansion, the +2 tower ladder - the constructive witness record), dag_sweep_results.json (the DAG census: 18 rungs, the sharing topological not functional, the genb collapse bracket labeled), lpq_nonvacuity.json (the Q-certificate feasibility: support-side feasible at every fractional rung, fully satisfiable at (10,12), the (12,10) escape infeasible through exactly one named point), intersection_check.json (the Q1b contact instrument at the census rungs - its first verdict under re-check per the defeats3 anchor diagnosis), n16_pairwise.json (the recovered n=16 deep rows' pairwise bank). The new banks since Docs-4: intersection_correct.json (the corrected intersection - the premature negative OVERTURNED, see its card), dnf_intersection.json (the DNF-class parallel contact: the FULL reading EMPTY everywhere - the S2 negative generalizes to S0, the gap mechanism-shaped not class-shaped; the new/repair reading NONEMPTY at 7 of 11 rungs - the S0 Route B viable at the shallow rungs, budget-fragile at depth), dag_supply.json (the SelDag Piece A bank: the window-wise discharge's data half closes at (6,2), (6,3), (8,3) at err-frac 1.000 dodge 0 - the s=1 wall CLASS-DEPENDENT, it does not survive the track's own w=1 class), seldag_breakdown.json (the SelDag discharge's decomposition, see its card), growth_law_reformulation.json (the growth-law audit, see its card), seldag_all_breakdown.json (the forall-discharge's WATSON breakdown (run 523): the split - U-CLASS the formalization gap (G1/Block5v in flight), U-PARAM pure depth at s &gt;= 2 (dag_census_ext reading it) with a GENUINE ABSENCE named at s=1, U-CERT the only genuinely-new-mechanism axis priced last; the decision: KEEP the schema form as the completion, any uniform push re-scoped to s &gt;= 2 with the s=1 wall named) - with the instruments (d_checker, d16_analyzer, antimult_check, weak_dual_pairs, pairing_graph, s2_sweep, s2_placement, weak_dual_receipts_gen, dag_sweep, s2_pairwise, s2_trajectory, lpq_nonvacuity, intersection_check, n16_pairwise, dag_supply, dnf_intersection, batch_split) in runs/instruments. THE NEW BANKS SINCE DOCS-5 (Docs-6, runs 526-555's landings): g2_leaf_pin.json + g2_leaf_pin_windows.json (the G2 leaf-semantics pin: 13/13 window readings reproduce, the scoping finding - see its card), coupling_relaxed_verdict.json + coupling_relaxed_verdict.md (the (12,10) wall's closure under the relaxed premise - see its card), nat_premise_rungs.json (the NAT-premise's non-vacuity at every real rung - see its card), n16_pairwise_areduced.json (the A-set-level reduced pairwise - see its card), dag_census_ext.json (the extended DAG census: the frontier's receipts - see its card) - with the new instruments (g2_leaf_pin_rerun.py, finalize_g2_leaf_pin.py, nat_premise_rungs.py, n16_pairwise_areduced.py, dag_census_ext.py) in runs/instruments.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/intersection_correct.json">
        <h2><span class="tag data">Data</span> The Corrected Intersection</h2>
        <p>THE PREMATURE NEGATIVE OVERTURNED: the intersection check re-run at the ACTUAL cert-correct pair class (defeats3's forall-equality form - the class the old check mis-read as the errs-form), the enumeration exact (the fire-set decomposition + integer superset-SOS, no sampling, 128 block checks zero mismatches): the exists-form NONEMPTY at 5 of 6 rungs; MisclassAt's strict forall-reading SUPPLIED OUTRIGHT at 3 rungs (n=6 s=2,3 and n=8 s=3 - every cert-correct pair errs at the entering point, err-frac exactly 1.000, dodge 0); the residual negatives exact and named (the s=1 dodging pairs 48/72 - the |cert| = 3 boundary; the n=8 s=2 single-head vacuity banked honestly as VACUOUS). THE S2 ROUTE B'S IMPLICATION: the misclassification obligation MET at every sampled rung with s &gt;= 2 - the constructive selection's misclassification half viable at those samples.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/rung_n16_results.jsonl.batched.jsonl">
        <h2><span class="tag data">Data</span> The Batch-Split Ledger</h2>
        <p>THE FALSIFIER-WATCH'S CROSS-BATCH ARTIFACTS REMOVED, THE WITHIN-BATCH DATUMS CONFIRMED REAL: the 29 rows are TWO measurement batches interleaved by s (batch identification by A-set content matching - no batch field exists; two rows one batch iff the A-sets equal or nested; B1 the 14-bit covers s=1, 16-24, B2 the 16-bit covers s=1-19), the pair checks run WITHIN batch at consecutive rungs only, the rows batch-tagged in the sidecar (the source untouched). THE CORRECTED VERDICTS: 26 fires -&gt; 23 (8 file-order pair fires removed as cross-batch artifacts); F2b and Q2b: ZERO within-batch fires (the plateaus were pure interleave); THE HONEST DATUM CONFIRMED: F4 still fires within-batch at s=20 (+6, 42-&gt;48 in B1) - a real within-batch falsifier, not an artifact. The batch-split utility (batch_split.py) runs F2b/F3b/F4/Q2b within batch with the --tag sidecar.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/growth_law_reformulation.json">
        <h2><span class="tag data">Data</span> The Growth-Law Audit</h2>
        <p>THE AUDIT'S HEADLINE: THE OSCILLATION WAS IN THE ROW ORDER, NOT IN THE DATA - the 29 rows are 24 distinct rungs (the two-batch duplicates at s=16-19 and s=1). The three candidate structures REJECTED-AS-ARTIFACT: the depth-2 pairing reproduces EXACTLY as cross-batch jumps (within either single batch no negative deltas - the recovered batch monotone with ACCELERATING deltas +3..+6 at s=16-24); the nu* fractional-recurrence premise batch-unstable at s=16-19 (what survives: nu* in {{s+0.5, s+1}} on all 29 rows - the B-envelope, the only batch-stable statement); the 14/10 tower oscillation two constant readings interleaved, not a period-2 process. The candidates banked, ALL FILTER none promoted: A-prime (the within-batch monotone growth accelerating at depth), B-envelope, B-recurrence (the bites exist, the spacing OPEN), C-tower (the saturation, at most one regression - the naive min(2s,14) law breaks at s=16), D-phase (the axis phase -&gt; the ham1-ball phase framing) - each with falsifiers keyed to s=25-32; no candidate carries &gt;= 3 batch-stable confirmations of its distinctive part.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/seldag_breakdown.json">
        <h2><span class="tag data">Data</span> The SelDag Breakdown</h2>
        <p>THE SELDAG DISCHARGE'S DECOMPOSITION (the pre-grind discipline - the breakdown before any grind session): load 2 (the cut-representability of the cert-correct (s+1)-circuits) CLOSES AT THE INVARIANT CERTS (F2: the noCutEx mechanism - outs-empty means constant-FALSE - can never fire inside SelDag's quantifier, an invariant cert contains an ON point; the falsifier dichotomy_half_dies re-scoped a DOMAIN MISMATCH, not a refutation); load 1 (the misclassification clause) HONESTLY RESTATES TO ONE CLAUSE (F3: every cert-correct (s+1)-gate DAG circuit errs at the entering point - with which the step closes directly; not a weakening, the repaired-pair machinery stays banked as the interpretive layer); F1: the DAG class's function-level identity (a DAG circuit's function is a flat OR of its reachable MidRich leaves - the corrected census bank is already the class-level datum for load 1). The parallel evidence read cell-by-cell: supplied at s &gt;= 2 (err-frac 1.000, dodge 0), NOT SUPPLIED at s=1 (the dodgers named 48/716, 72/1392) - the same wall shape the S2 Route B carries. The successor bank (run 523): seldag_all_breakdown.json - the forall-discharge's split (the formalization gap, the parametric depth at s &gt;= 2, the named s=1 absence, the cert-shape universal priced last; the schema form kept as the completion).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/seldag_all_breakdown.json">
        <h2><span class="tag data">Data</span> The SelDag Forall-Discharge Breakdown</h2>
        <p>THE FORALL-DISCHARGE'S DECOMPOSITION (run 523, the same pre-grind discipline): the forall-discharge is THREE nested universals plus one existential, and they obstruct at different depths - THE SPLIT IS THE FINDING: U-CLASS (a FORMALIZATION gap, not a data gap: the DAG class's function identity derivable from Block5h's banked receipts, empirically 0-mismatch - G1's territory, Block5v landed, see its card); U-PARAM (split by s: at s &gt;= 2 PURE DEPTH - dag_census_ext's verdict banked, see its card; at s = 1 a NAMED ABSENCE - the census w&lt;=2 class at the loop's own certs supplies nothing); U-CERT (the only axis where a GENUINELY NEW MECHANISM might be needed - the cert-shape push priced LAST); E-P (the witness set LARGE - no per-point grind forced). THE OBSTRUCTION'S DEPTH ANSWERED: SPLIT - at s=1 genuine absence (more windows cannot bank the failing instances); at s &gt;= 2 parametric coverage + one formalization (the supply COARSE: a (cert,w)-level property, the entering point always Hamming-1 from a cert point, the supplied region a block). THE DECISION: KEEP the schema form as the completion; bank G1; re-scope any uniform push to s &gt;= 2 + the track's own family with the s=1 wall named; price the cert-shape push last.</p>
      </a>
      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/dag_census_ext.json">
        <h2><span class="tag data">Data</span> The Extended DAG Census</h2>
        <p>THE FRONTIER'S RECEIPTS' INSTRUMENT (the three extensions over the banked dag_sweep: depth to 5, the notref axis, support to 3; 28 rungs resolved, the instrument exit 0, 32.5s, the full honesty meta with leaf-eval/head-T/rep-OR 0 mismatches on every stratum, nested-vs-closure EQUAL, the notref scalar cross-check 2,000 words / 0 mismatches): PIECE 2 (DEPTH) HOLD - the banked resistance rows extend CLEANLY to the deeper budgets, at both windows even a 5-gate DagGate budget leaves the hard ON point uncoverable, NO COLLAPSE at s=4 or s=5; PIECE 3 (NOTREF) ABSORBED - the exhaustive census (424,515 forms at n=4, 1,701,560 at n=5) found the notref-extended class words IDENTICAL to the banked class words at s&lt;=3, the notref's only cheap new word already expressible positive-only, so the notref NEVER APPEARS IN ANY COVER (0 events at every rung) and the polarity's resistance rows coincide with the banked rows - Block5o's collapse falsifier stays shaped; PIECE 4 (SUPPORT) THE DECISIVE AXIS - w=1/w=2 RESIST at every rung at both windows, w=3 RESISTS at n=4 but COLLAPSES AT n=5 (a single support-3 leaf is a full-correct SAT_5 circuit, corroborated independently by the SAT datum's min-literal DNF cover) - the certificate's survival under the sharing is w-DEPENDENT, a banked negative at this window. The honesty: FILTER instrument, empirical rows never a proof; every census exact-as-a-set except n=5/w=3/s=3 (sampled at the stated rate, flagged on the row, its verdict a valid COLLAPSE); window limits n=4/5 only, everything below the window out of scope.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/g2_leaf_pin.json">
        <h2><span class="tag data">Data</span> The G2 Leaf Pin</h2>
        <p>THE PIN + THE HEADLINE REPAIR (the instrument g2_leaf_pin_rerun.py + finalize_g2_leaf_pin.py; the pin + the re-run, not the formalization): (1) THE PIN - a MidRich leaf is an ARBITRARY Boolean function on a chosen wire support (a Nodup wire list + a FULL truth table, MSB-first patIdx; the window's w = the PER-LEAF SUPPORT BOUND, not a pin count; the literal-subcube model is the single-true-row special case and STRICTLY POORER - 10 both-wire tables vs 4 subcube conjunctions at support 2, XOR not even a half-space); the recount receipts 164/298/18 base pools exact. (2) THE RE-RUN: 13/13 window readings reproduce the banked supplied blocks EXACTLY (CSP exact + ENUM full + FORCED pinned, three methods per window); the forced-leaf prediction EQUALS the supplied set everywhere; the S-INVARIANCE (F-A1) mechanized - the forced-leaf argument consumes NO leaf count, only the cert and w. (3) THE (6,1) MISMATCH RESOLVED as a two-part repair: the miniature's OFF-set misapplication (a derivation error, the entering point enters at s=2) + the truth-table richness (the XOR exhibit, exactly 1 of 109 dodgers, the other 108 genuine two-leaf pairs). (4) ***THE SCOPING FINDING***: the supply datum is a &lt;=w-SUPPORT-SCOPED property - the SUPPORT-FREE clause (which Block5u's SelDagOne and Block5v's OrFnDatum quantify) is FALSE AT EVERY WINDOW WITH A CERT-CORRECT CLASS (the trivial all-support dodger verified cert-correct + a structured 2-leaf dodger at (6,2); the support-free supply set EMPTY, CSP-confirmed; the census's 0-mismatch cross-check sampled leaves from the base pool only and could not see the gap) - THE REPAIR: scope the clause by the support bound (OrFnDatumW/SelDagOneW), NO BANKED PROOF WEAKENED. F-G2b (pre-registered) DOES NOT FIRE. Companion bank: g2_leaf_pin_windows.json (the per-window readings).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/coupling_relaxed_verdict.json">
        <h2><span class="tag data">Data</span> The Coupling-Relaxed Verdict</h2>
        <p>***VERDICT (a): THE WALL CLOSES.*** The (12,10) wall's banked form: the exact-cover certificate (Lambda == 1 on support + {{p}}) infeasible at exactly ONE escape point p = 101100000100 (the support rows force the three pairing-triangle classes to total 3/2 and every tight cube in those classes covers p, 176/176 + 48/48 + 48/48, so Lambda(p) is forced to 3/2 != 1) - CRUCIALLY the wall bites only in the EXTRACTION: the consumption side (certificate_mass_netQ) already takes the p-unit as an INEQUALITY and the NAT-form lpChargeCert was always relaxed at p. THE RELAXED FORM: chargeCertQ := members nonneg/admissible/tight-where-positive AND Lambda == 1 EXACTLY ON THE SUPPORT AND 1 &lt;= Lambda(p) (the p-unit as a cover, not an equality; the mass identity deliberately not a hypothesis). THE VERDICT: THE RELAXED HYPOTHESIS HOLDS AT THE FAILING INSTANCE - the banked support-side certificate OVER-SATISFIES the p-unit there (Lambda(p) = 3/2 &gt;= 1); the coupling that broke the exact form is exactly the over-satisfaction the inequality form absorbs; per-point 38/38 at (12,10) (vs 37/38 exact), all at (10,12), controls trivial - one p-independent certificate family. THE KERNEL-CHECKED PIECES (ScratchCouplingRelaxed.lean exit 0, zero errors/warnings, the two standing sorries 466/1457 untouched): stall_failure_explained_chargeCertQ + chargeCertQ_of_lpQOptimal (the strict-weakening package; the converse FAILS at the failing p). THE RECORD'S READING UPGRADED: the closed-but-vacuous-through-one-point boundary is NON-VACUOUS under the relaxed premise. No claim that the relaxed premise is the LP's optimality - it is the certificate handed directly.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/nat_premise_rungs.json">
        <h2><span class="tag data">Data</span> The NAT-Premise Verdict</h2>
        <p>K6'S DOCUMENTED UNBUNDLE FOLLOW-UP ANSWERED (the instrument nat_premise_rungs.py, rows-only, NO 3^n enumeration). THE PREMISE'S EXACT FORM: lpPackingOptimal (Block2 section-10.0, the NAT-list form: no feasible natural-number assignment beats the fractional dual's mass), consumed by stall_failure_explained_lp with hfrac as the data-side rung receipt. THE METHOD: the rows' own certified LP optima (the holds side: every NAT assignment is a real nonnegative assignment, so the row's nu bounds every feasible NAT assignment) + THE BIND TEST (the scaled dual is itself a feasible NAT assignment iff every positive weight is half-integral; then mass = M = 2*nu exactly - the premise's inequality an EQUALITY at a class member). ***THE VERDICT: THE NAT-PREMISE IS NON-VACUOUS AT EVERY REAL RUNG - 29/29 HOLD WITH CONTENT, 29/29 BIND, 0 SLACK-OPEN.*** At every real rung the fractional dual is half-integral (denominators 1 and 2 only - the rows' internal apparent anomaly at n16 s=9/11/13 resolved as ZERO-WEIGHT entries, not sub-half weights). WHAT IT PRICES: the stall edge sits EXACTLY ONE MASS-UNIT above the attainable top (M attained, M+1 unreachable by the row LP-optimality datum) - the fractional stall-side's completion priced EXACTLY, no slack to hide the boundary in. THE HONEST SPLIT (the parity receipt, not the premise): hfrac (nu = s + 1/2) matches only 6/29 rungs - the rungs where the full hypothesis set instantiates at the row's own (s,nu); the margin-1 rungs bind the premise identically but do not satisfy the parity identity at their own s - RUNG-SELECTIVE BY ARITHMETIC, never a defect of the premise itself.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/record/data/n16_pairwise_areduced.json">
        <h2><span class="tag data">Data</span> The Reduced N16-Pairwise</h2>
        <p>THE A-SET-LEVEL FORM OF STEP 2'S THIRD CHECK (the instrument n16_pairwise_areduced.py, 12.5s runtime, ***NO 3^16 ENUMERATION ANYWHERE*** - the inputs the rows' own fields; the parked sweep NOT restarted). THE METHOD: cert = A[:-1] (the banked entering form, the row's own entering point flagged never merged), the labels re-derived with run177's own oracle, the pair class = the row's own cert pairs (cert-correct by construction), the INDUCED RULE defined and stated (the cover terms absent - the pair classifies an entering point by the member agreeing with deeper in the agreement-prefix metric, a tie leaves it undecided); the self-check caught a REAL AGGREGATION BUG mid-build (an early s=1 SUPPLIED was the bug's artifact; the banked numbers the corrected matrix-verified ones). THE PER-ROW VERDICTS: AT s=1 (BOTH FAMILIES) ***DODGED*** (the single cert pair fully decides 24 fresh neighbors and dodges at every one; the row's own entering point a TIE - the A-set-level echo of the banked F-A4 s=1 wall); AT EVERY DEEPER RUNG: the data LEANS TOWARD ERRING (err-frac 0.44-0.75 rising with the rung, dodgers named at member level) but ***NO FRESH ENTERING POINT IS EVER FULLY DECIDED*** - the tie mass structural, the MisclassAt form never reached, ***OUT-OF-SCOPE at all 27 deep rows***. THE F-A2 HAMMING-1 SIGNATURE FAILS AT EXACTLY ONE ROW - 16-bit s=8 - banked as found, never smoothed. THE HONEST READING: the third check cannot close at n=16 from the rows' own data; this does NOT gate step 3 - the toy body's general case reads off the banked n&lt;=12 discharges; the n=16 instance-level extension stays open unless the covers are recovered by another route than the parked relaunch (the user's say or a new source).</p>
      </a>
      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5c.lean">
        <h2><span class="tag doc">Lean</span> Block5c - The Step's Structure</h2>
        <p>The condition-F formalization: E(rest), the exact biconditional, the resistance transfer closed (trackInvC_step), the batch re-cut, and the one named selection sorry.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5d.lean">
        <h2><span class="tag doc">Lean</span> Block5d - The Conditional Closure</h2>
        <p>SelC and the forall-s closure: trackInvC_all_conditional (SelC -> forall s, TrackInvC s), both base conventions at 0 and 1, the batch variant and its non-reducibility wrinkle.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5e.lean">
        <h2><span class="tag doc">Lean</span> Block5e - The Route B Scaffold</h2>
        <p>The transfer engine (termSat_congr, dnfVal_congr_ball, misclass_of_headLocked), the free radius data 2k &lt; n, and the three named helpers D1/D2/D3 each keyed to its empirical datum.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5g.lean">
        <h2><span class="tag doc">Lean</span> Block5g - The Depth-4 Mirror (S3-D1)</h2>
        <p>The depth-4 class's step machinery, BR3-d's mirror one layer up, zero sorries: the D4 encoding + the two-layer congruence evalD4_congr_head, the F4 biconditional, the step certInvD4_extend, the SelD4 packaging and both conditional closures - AND THE HONEST CONTAINMENT SURPRISE: every depth-4 gate evaluates identically to a flat truth-table gate (resistsD4_of_resistsRich), so at the gate-count measure the whole D4 class sits inside S2 - the extra layer is priced (the inner budget), not class-widening; the genuinely new content waits at the sharing (S3-D2).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5h.lean">
        <h2><span class="tag doc">Lean</span> Block5h - The Sharing Test (S3-D2)</h2>
        <p>The crossing's test, both breaks kernel-checked, zero sorries: the DAG encoding (DagGate = leaf | ref, the sharing's atom - the ref consumed at ZERO extra size, the size counts shared gates once), the congruence engine half SURVIVES the fan-out sharing (dagLookup_congr, evalDag_congr_leaf), the NO-CONS-DECOMPOSITION theorem (the sharedEx exhibit - a shared gate feeding 2 consumers has no head+rest decomposition at any rung: the sharing is exactly what kills the cons shape), and the S2 backward direction REFUTED at the cut form (cutTransfer_breaks - the cut's contribution reaches the top only through the topology). The survivors named: the congruence engine, the errs-set layer, the forward direction - and the missing wiring/reachability side condition.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5i.lean">
        <h2><span class="tag doc">Lean</span> Block5i - The S2 Discharge Trajectory (S2REFORM)</h2>
        <p>The S2-side's discharge trajectory complete in its conditional form, the S0 trajectory mirrored exactly, zero sorries: the batch machinery (BatchNewS2, defPairF3Batch - the point-existential inside the per-pair quantifier), the pairwise-to-batch bridge via the singleton batch, the depth-conditional reformulated helpers pinned definitionally to the 2k-form (generalization no weakening), the S2 pinFrontier analogue with both candidate laws banked, and the batch-escape's S2 status banked precisely: batchF3_of_pairwiseData proven - the batch form structurally EVADES the single-head lock, not discharged.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5j.lean">
        <h2><span class="tag doc">Lean</span> Block5j - The Constructive Selection</h2>
        <p>Q1's freshness half closed, the errs-point witness COMPUTED not filtered-for, zero sorries: the finite input space banked as a List (inputsList + valOf inverting bitsOf), the errs computation fully computable (errB/errsIdx/errsFilter/firstErr - decidable at the toy scale, no Prop-level choice), first_err_exists delivering firstErr as THE WITNESS with the firstness clause, the freshness derivation errs_not_in_cert proven never assumed, and the head's-own-form receipts (agree_all_of_len, fresh_not_full_agree - the formal reason the placement transfer is falsified at the sampled S2 windows, now kernel-checked). The misclassification half named exactly as the data obligation.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5l.lean">
        <h2><span class="tag doc">Lean</span> Block5l - The Misclassification Data-Supply (Q1b)</h2>
        <p>Q1b ANSWERED - none of the available structure supplies MisclassAt, and the question narrows to an exactly-stated empirical intersection check, zero sorries: the trajectory's Hamming-1 signature CANNOT supply it (the certificate-side facts pin cert points only, and the errs point is precisely NOT a cert point), the over-prediction case transfers but on an unconstrained hypothesis-form (RestTrueAt), the under-prediction case stated as an IFF never glossed (PairFalseAt), the computable intersection machinery banked (errsPoints, allPairErrPoints, the lift misclassP_of_allErr_member), and the selection-rule form (constructive_sel_from_intersection, step_from_choice) - the gap narrowed to the rest-value condition at the errs point, for the instrument to contact.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5k.lean">
        <h2><span class="tag doc">Lean</span> Block5k - The Q1b Probe (reconciled)</h2>
        <p>Q1b's probe: the misclassification obligation's data-supply question WATSON-separated, the analysis kernel-checked at the probe instance: the trajectory's Hamming-1 signature CANNOT supply MisclassAt (the probe's entering point IS Hamming-1 from the cert's single ON point and MisclassAt STILL FAILS - falsified, not argued away), the cover's structure CANNOT supply it (the pair's err at p decided by the pair's OWN values - the cover's err an inert hypothesis; the pair binds only ON cert and the errs point is precisely not a cert point), the per-pair data form cannot assemble the one-point obligation (the gap survives the batch escape), and the direct construction answered NO at the probe. RECONCILED (run 503): the workspace's MAIN-verified copy is canonical - the repo's longer alternate copy overwritten, identical now; the corrected intersection (the actual cert-correct pair class) overturned the premature negative.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5m.lean">
        <h2><span class="tag doc">Lean</span> Block5m - The Budgeted Composition (the frontier's first lever)</h2>
        <p>The budget's bite formalized, zero sorries: the budgeted D4 class (Bud4 b G, the per-gate inner budget), the saving instance kernel-checked (the XOR-on-2-wires: the composed inner at richSize 2 vs the flat table's 4 rows, the same function on ALL inputs, the saving 2 &lt; 4), the restriction instance at the honest corner (any function with a TRUE point needs inner richSize &gt;= 1 - every budget-0 gate is constant-false), and the transport's direction pinned: the S2 resistance IMPLIES the budgeted resistance (a restriction, never stronger), with the two exact-strength datums (resistsD4B_iff_resistsD4 at b &gt;= 1; resistsD4B_zero_iff at b = 0). THE HONEST COUNTERWEIGHT the kernel rejected: a MidRich gate is an arbitrary truth table, so a ONE-gate inner realizes EVERY flat gate's function - the naive premise banked as its exact negation. The budget's bite: NOT in the function set, IN the description accounting, at the b = 0 corner only as a real restriction.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5n.lean">
        <h2><span class="tag doc">Lean</span> Block5n - The Two-Ledger Measure (the frontier's second lever)</h2>
        <p>The composed-size measure's honest form, zero sorries: THE SHARING'S DESCRIPTION SAVING KERNEL-CHECKED BY RFL - descPrice sharedEx = 8 (the atom ledger 4: the shared gate's table counted once; the bond ledger 4: two ref edges at log2(i+1)+1 = 2 each) vs descPrice unsharedEx = 12 - the saving 4 bits; the banked dagSize UNDERCOUNTS (sharedEx_size 3 &lt; 8, composedSize_lt_descPrice). THE NO-SUM DISCIPLINE KERNEL-CHECKED (ledgers_distinct_units): the description ledger and the action ledger are SEPARATE fields, mutually non-determining - no TwoLedger -&gt; Nat or combining operation anywhere. Both transports banked: dagSize_le_descPrice (the undercount direction) and the cap-carried upgrading (the per-fragment cap carried as a hypothesis, NEVER a ledger sum).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5o.lean">
        <h2><span class="tag doc">Lean</span> Block5o - The Internal-Not Polarity (the frontier's third lever)</h2>
        <p>The errs-set polarity at the internal-NOT composition, zero sorries: the notref encoding (DagGateN = leaf | ref | notref, the strictly-earlier order, the variant preserving the size) at the ZERO-BIT PRICE stated honestly (notref_eighth_operator: the notref's description price = the ref's price, the flip the free Bool.not - the negation carries the polarity priced by its consequences, not its bits), the LOCALITY THEOREM in its exact form (errs_flip_local: the errs flip at a point IFF the point is DECISIVE - both halves, the OR-false half included), and the polarity-collapse falsifier's shape banked (polarityCollapse with the proven consequences: the errs membership inverts on the WHOLE certificate, the errs-set becomes the clean-set, the ON-point false-negatives and the OFF-point false-positives invert per sign) - the data question named, never banked.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5r.lean">
        <h2><span class="tag doc">Lean</span> Block5r - The Levers' Integration</h2>
        <p>The three banked levers' forms consumed into the composed classes' unified machinery: the budgeted-D4 invariant-side (CertInvD4B with the compact receipts pinned at richSize 2 &lt; 4), the measure's consumption (the D4 class's own two-ledger price d4DescPrice, the undercount theorem, the resistance clauses restated at the finer measure with BOTH transports), and the polarity's consumption (the NOT-extended class's certificate-side, the locality theorem's consequences, the polarity-aware resistance forms - a CLEAN certificate becomes FULLY-ERRS after a collapse). The unified statement CertInvComposed with the honest scope pinned kernel-checked: the assembly adds NOTHING beyond the conjunction (the resistance carried PER CLASS). The gaps named honestly: the DAG and NOT-extended legs have no banked resistance receipt (the machinery, not data); the exact-to-&lt;= step not claimed.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5p.lean">
        <h2><span class="tag doc">Lean</span> Block5p - The Reachability Predicate (S3-D3, session 1)</h2>
        <p>The topology's first appearance in the machinery: ReachDag (the inductive form over the strictly-earlier refs) with the computation and the Decidable instance on the gate list ALONE (no eval, no input quantification), the instantiations (the sharedEx reachable via both consumers; the piece-2 pre-check: ReachDag EXCLUDES cutEx's cut wholesale), the banked negative reachDag_not_upward (the reachability closes DOWNWARD along ref edges, never upward), and the soundness lemma reachDag_sound PROVEN: a reachable cut's firing propagates VERBATIM to the top - each chain edge a pure alias - so the pricing's form-(a) falsifier (the reachable-but-masked cut) DOES NOT FIRE; masking lives where gates compose over other gates' values, not in the alias class. The real simplification kernel-checked: evalDag_cut_account + cutTransfer_repaired_closes - the S2 backward direction's exact form, the B5H refutation exhibit excluded. THE BLOCK5K DISCREPANCY RECONCILED: the workspace's MAIN-verified copy canonical, the repo overwritten, identical now.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5q2.lean">
        <h2><span class="tag doc">Lean</span> Block5q2 - The Repaired Cut-F + The DAG Step (S3-D3, session 2)</h2>
        <p>The chain's pieces 2-3: the repaired condition-F's FULL BICONDITIONAL defPairFDag_iff_full (the size + ReachDag + cover + both glosses IFF the forall-j-in-S-ReachDag + defPairFdag; the forward half unconditional, the noOver gloss conditional on the reachability side condition), TWO kernel-checked negatives (the inert unreachable cut under a constant-TRUE top; the unwired cutEx with an all-OFF certificate firing where the circuit says FALSE - the exact clause the S2 two-independent-evals identity derived and the cut form cannot), the DAG-class step machinery (the dichotomy constructive along cert's spine, the invariant CertInvDag/TrackInvDag, the SelDag packaging with BOTH bases - the rung-1 base honest: A5 rides the banked a5_rich_resists through the 1-gate DAG's leaf form), and the pricing's falsifier REAL AND BANKED AS A THEOREM: dichotomy_half_dies - the every-gate-shared noCutEx exhibit admits NO cut representation at rung 2 - the selection load non-vacuous, its failure mode priced never claimed.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5s.lean">
        <h2><span class="tag doc">Lean</span> Block5s - The Step-5 Skeleton</h2>
        <p>The forall-n formalization's structure, pre-drafted so the final assembly is a fill-in: the unified forall-form TrackInvComposed s (the rung-indexed conjunction of the S0/S2/D4/DAG track invariants, the four leg-extractors, the fill-in slot trackInvComposed_all with the four selection hypotheses carried UNDISCHARGED), the schema form honestly pinned (DemonstratedWindows = [14, 12, 10] as a ledger; schema_not_uniform KERNEL-PINS the distinction - the uniform claim NOT stated anywhere), and the strata chain's verdict: S0 -&gt; S2 -&gt; D4/D4B chains upward (the transports chained at the certificate level; the S0-&gt;S2 leg consumes the S0 resistance at s*2^w terms - the flattening's cost, no parameter-matching transport claimed), the general S2-&gt;DAG transport named as the hypothesis-shaped obligation, and the RUNG-1 CORNER chains into the DAG (resistsDag_one_of_resistsRich, certInvDag_one_of_certInvAC0). The fills one-for-one: the four selection discharges, the DAG chain link's data question (priced by the kernel-checked dichotomy_half_dies), the schema's uniform claim deliberately never stated.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5t.lean">
        <h2><span class="tag doc">Lean</span> Block5t - The Load-2 Lemma (SelDag Piece B)</h2>
        <p>SelDag's load 2 discharged at the lemma level: cutRepr_at_invariant - at every invariant cert the cut representation EXISTS (an outs-empty circuit is never cert-correct on an invariant cert - the constant-FALSE errs at the ON point; given outs nonempty an out is reachable and cutRestSize [j] c = s), consumed as selDagObl_load2_of_CertInvDag (SelDagObl's second conjunct holds at every CertInvDag instance). The falsifier's re-scope banked, staying true and staying banked: the noCutEx exhibit is a DOMAIN MISMATCH, not a refutation - its all-OFF cert carries no invariant instance, so the exhibit falsifies only the bare-universal reading (dichotomy_half_dies_rescoped gains the outside-the-quantifier conjunct; dichotomy_half_dies_bare_universal keeps the genuine falsification). F-B1's cheap form closed (nilEx at every (s,w,n)) and F-B2's filter-count glue pinned.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5u.lean">
        <h2><span class="tag doc">Lean</span> Block5u - The One-Clause Discharge (SelDag Piece C)</h2>
        <p>The SelDag discharge's completion at the sampled windows: the one-clause obligation SelDagOne (every cert-correct (s+1)-gate DAG circuit errs at the entering point; the load-2 clause NOT part of it), the step certInvDag_extend_one (THE ONE CLAUSE ALONE - plus freshness and length, DERIVED never assumed - closes the invariant's step: no cut, no repaired pair, no support/width side condition consumed), the headline reduction selDag_reduces_to_one_clause (at the invariant certs SelDagObl and SelDagOne have the SAME STEP-SUPPLY uniformly in the entering point, both biconditional directions closed), and the window-wise discharge banked at the schema form: (6,2), (6,3), (8,3) at err-frac 1.000 dodge 0, (8,2) riding the FULL reading, plus the S=1 WALL'S CLASS-DEPENDENCE (the track's own W=1 class at the A5 window RE-OPENS the rung-1 step - brute-force exact at both cert readings, s=1,2,3). The honest scope: the step-supply iff, NOT the pointwise obligation iff; the s=1 wall at the census w&lt;=2 class named, not proven in Lean.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5v.lean">
        <h2><span class="tag doc">Lean</span> Block5v - The Function Identity (G1)</h2>
        <p>The forall-discharge's breakdown piece G1 banked class-exact, zero sorries: dag_function_identity - a DAG circuit's function = the flat OR of its reachable MidRich leaves' evals (the engine: the strictly-decreasing flow relation FlowL, the resolution-chain induction riding the banked dagLookup_coherent, flow_reach for the chain's edges, the banked reachDag_sound for the converse half; unreachable gates and pure-wire refs contribute nothing); the PADDING CLOSURE (every OR-function over &lt;=(s+1) MidRich leaves lifts to an exactly-(s+1)-gate DAG by dead-leaf padding - function preserved, real leaves reachable, dead leaves unreachable); ***THE HEADLINE dag_fn_class_exact: the cert-correct size-(s+1) DAG functions ARE EXACTLY the &lt;=(s+1)-leaf OR-functions correct on cert*** - the breakdown's EXACTLY kernel-checked, both closure directions. THE CLASS-EXACT UPGRADE: the corrected census's OrFnDatum SUPPLIES SelDagOne outright (the forall-over-all-Ac0Dag REDUCES to the class-level forall), the six sampled windows re-banked at the census's own class level (windows_class_exact_discharge; the (8,2) primary cell EMPTY, vacuous under F-A3, never a datum). THE HONEST PINS: per-window class-exact, NEVER uniform (the schema form's standing; U_CERT and U_PARAM stand as the breakdown priced them; the s=1 wall at the census w&lt;=2 class remains the named class-dependent absence F-A2/F-A4); the repaired-pair generality strictly stronger, never consumed by the step; the 0-mismatch cross-check (108,203/1,018,507/595 checks, 1200 sampled DAGs, 300 lift checks) the confidence datum, this file the bank.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5w.lean">
        <h2><span class="tag doc">Lean</span> Block5w - The S0 Route B's Discharge (the Six Viable Windows)</h2>
        <p>The S0 Route B's discharge at the six viable windows (n,s) in {{(8,2), (8,3), (10,2), (10,3), (12,2), (12,3)}}, zero sorries, all kernel-checked over Statement.lean's OWN definitions: (1) THE FINITE-CLASS FORM - the recorded heads pool (4/6 terms; at the viable rungs the recorded new_terms = repair_terms = the rung's cover terms, generator-checked), the FINAL-STEP cover as the freshness carrier (the RUNG-UNION reading has the IDENTICAL NEW/REPAIR intersection lists but errs cert points, so it cannot carry freshness), the entering cert (= the run's A minus its tip), the pick (the intersection's first point), the intersection points + the banked counts as literals; the kernel checks: full-width heads, uniform+distinct cert, cover-correct-on-cert, pick errs + fresh, pick in the intersection, the whole listing's errs + freshness, the counts. (2) THE DNF MIRRORS all PROVEN: errsPointsD/allPairErrPointsD (B5L's filter mirrors), MisclassAtPD (pinned definitionally to B5C.certInvC_extend's hF load), the freshness derivation errs_not_in_certD (NEVER ASSUMED), the selection-rule chain, and the per-window schema routeB_window_step_DNF/trackInvC_step_window_DNF - the intersection's nonemptiness + the two named loads imply the misclassification at the entering point, implying CertInvC (s+1) n / Closure.TrackInvC (s+1). THE AXIOM FOOTPRINT identical to the banked B5C.certInvC_extend's own (propext, Classical.choice, Quot.sound) - nothing new introduced, no sorryAx. THE HONEST SCOPE: the SCHEMA FORM (DnfWindows, 6 windows + schemaD_not_uniform - the (7,7) refutation of uniformity, Block5s's discipline); THE COUNTERWEIGHT full_empty_all (the FULL reading EMPTY at all 11 sampled rungs - the S2 negative generalizes to S0, the gap selection-mechanism-shaped); the dodge anatomy kernel-checked (the pattern class HAS constant-TRUE and HAS NO constant-FALSE term; the computed firstErr IS DODGED at every sampled rung - firstErr_dodged_all - so the pick rides the intersection, never the first); THE FRAGILE RUNGS s &gt;= 4 NAMED NOT CLAIMED (FragileRungs = (8,4), (10,4), (12,4), (12,9), (12,10), disjoint from the viable windows; (12,4) NONEMPTY in the bank but beyond the budget envelope). THE GENERATOR (gen_block5w.py) re-derives every banked verdict from dnf_intersection.json + d_checker_results.json with its own reimplementation of the toy semantics, exits 1 on any mismatch - it caught two real facts (the recorded-heads pool != the RUNG-UNION sample at s &gt;= 4; the bank's 64-point listing truncation where the full count is 116/450/234). THE REMAINING FILLS named as hypothesis-form loads, never discharged by trickery (Block5z's territory): per window DnfDatumN_S + HeadsCompleteN_S + hcert; freshness and length are NOT loads - PROVEN.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5y.lean">
        <h2><span class="tag doc">Lean</span> Block5y - The Forced-Leaf Structure Theorem (G2)</h2>
        <p>THE FORALL-DISCHARGE'S GATED PIECE CLOSED, zero sorries, 1041 lines, all 19 key theorems verified axiom-free (propext/Classical.choice/Quot.sound only, no sorryAx - the axiom check banked at scripts/PrintAxiomsB5y.lean): (1) THE ENGINE: the pinned single-row leaf made CONSTRUCTIVE (rowTT/rowLeaf - fires exactly on the row-subcube pin_S(a), silent elsewhere, on the banked MidRich/midEvalR/patIdx semantics, MSB-first, never re-invented); ***g2_forced_iff_rowcheck - THE FORCED CONDITION iff ITS FINITE ROW-CHECK FORM - PROVEN FULLY GENERAL (both directions, NO WINDOW ENUMERATION NEEDED)***; rowLeaf_dodges (the falsifier-as-theorem engine: one lemma generates every dodger exhibit). (2) ***THE HEADLINE g2_forced_leaf_supply: FORCED cert w a p -&gt; satOfBits a = true -&gt; satOfBits p = false -&gt; OrFnDatumW w s cert p, FOR EVERY s*** + the forall-over-s collapse (g2_forced_leaf_supply_all_rungs) - ONE (cert,w,a,p) check banks the datum at every rung simultaneously; U_PARAM's depth axis closes STRUCTURALLY. (3) THE RE-SCOPED UNIFORM CONDITIONAL: OrFnDatumW/SelDagOneW (the support scope dagSupportW - the pin's repair, matching ResistsDag's existing scoping), the scoped class-exact transfer, the scoped step certInvDag_extend_oneW (B5U's mirror, no banked proof weakened). (4) F-G2C EXHIBITED: Block5v's support-free OrFnDatum proven FALSE twice (the trivial all-support leaf + the structured 2-leaf dodger - head support 3 &gt; w = 2, the scope LOAD-BEARING); the machine-checked divergence scoped_and_support_free_diverge (scoped HOLDS at (6,2), support-free FAILS). (5) THE WINDOWS: the pin's supplied sets kernel-checked as literals ((6,2) 8 pts; (8,2)-FULL 73; (8,3) 73; A5 w=1 87) with cardinality + per-point properties decided; ***FULL SUPPLIED-SET MEMBERSHIP IN FORCED PROVEN IN LEAN*** at (6,2) and at the A5 w=1 windows - the scoped datum SATISFIABLE AT EVERY RUNG s FROM ONE CHECK. (6) ***THE S=1 WALL NAMED AND BANKED: g2_s1_wall_6_1 / g2_s1_wall_8_1*** - the condition reads the empty set at the entering points exactly as the ledger says (dodger exhibits per ON point). THE HONEST SCOPE: supply claims SCOPED only; the necessity side (forced == supplied) is the pin's Python cross-check - Lean banks SUFFICIENCY; the (8,2)-SINGLE vacuity named not formalized; U_CERT REMAINS THE NAMED FILL (the cert-shape universal, G4's territory - consumed here only as a hypothesis, banked at the emitted windows).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block5x.lean">
        <h2><span class="tag doc">Lean</span> Block5x - The Frontier's Receipts' Consumption</h2>
        <p>***THE EMPIRICAL VERDICTS ARE NOW KERNEL THEOREMS*** (exit 0, zero sorries, 164 declarations, 9,676 lines; the axiom profile of the headline theorems propext/Classical.choice/Quot.sound only - words5_id depends on NO axioms, pure kernel computation): (1) THE DEPTH RECEIPTS (PIECE 2): the no-admissible-circuit WITNESS at all four emitted depth windows - depth_witness_4_4/4_5/5_4/5_5 (circuit level, via B5V's dag_function_identity reduction to reachable leaves) + depth_datum_4/5 (the OR-function level, budget-free); the hard ON point's uncoverability kernel-checked by decide over the emitted leaf class (70/112 leaves); the vacuity corollaries depth_dead_* (the cert-correct class EMPTY at the emitted certs - banked VACUOUS per F-A3, never as a supply datum); the both-directions class-exact correspondences depth_fn_exact4/5. (2) THE NOTREF ABSORPTION (PIECE 3): THE WORD-SET IDENTITY AT BOTH WINDOWS KERNEL-CHECKED - words4_id (3,178 = 3,178) and words5_id (23,564 = 23,564, axiom-free); the structural reading AS THEOREMS: flipLeaf_eval (the notref's zero-bit price in leaf form), canonN_absorbed + canonN_absorbed_rung3 (every notref-including canonical form's function realized by a positive-only &lt;=3-leaf list of the same &lt;=2 support), pos_embeds_N (positive subset-of notref, circuit level); the atom checks (leafMasks4/5_comp - every emitted leaf's complement mask IS an emitted leaf mask - the structural reason's finite form). (3) THE W=3 COLLAPSE EXHIBIT (PIECE 4'S BANKED NEGATIVE): the size-1 support-3 leaf circuit ex5 as Lean literals - ex5_full (full-correct SAT_5 kernel-checked over ALL 32 inputs), ex5_correct, ex5_cert, ex5_no_errs (the falsifier's kill - the errs set EMPTY, the dichotomy_half_dies precedent); packaged as collapse_exhibit5; the boundary's other sides kernel-checked (the n=4 w=3 witness rows + the clean-leaves note banked, that row's mechanism the packing bound, honestly split). (4) THE PACKAGING: block5x_packaged + the honest-scope ledger (the emitted-class form; the sampled/LP-trusted strata flagged: n=5 w=3 s=3 sampled 0.9991 under no theorem here; the s=1 rows' nu values solver-trusted, out of kernel scope; the circuit-level canonicalization named NOT claimed). THE REMAINING FILLS named in the ledger, carried never glossed. THE PROCESS NOTE: the file written early and compiled incrementally per section per the budget discipline; the sat pins emitted only after the Lean satOfBits head verified against the instrument's T-table at all 16/32 inputs (verify_block5x.py ALL CHECKS PASS).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block2.lean">
        <h2><span class="tag doc">Lean</span> Block2 Section 10 - The LP-Duality Layer (K6)</h2>
        <p>The stall-side's LP-duality layer, built by hand where Mathlib offered no finite Farkas: stall_failure_explained_lp_Q closed (the optimality premise route - signed Q-optimality + feasibility, the CS extraction with complementary slackness DERIVED from the mass arithmetic + the interchange, not assumed) and the falsifier anatomy kernel-checked in nine lemmas: all three falsifier instances fail BOTH the optimality premises and the charge certificate - THE PREMISE IS NOT WRONG. The one named remainder is farkas_exact_cover (the finite Farkas/strong-duality lemma, the next session's exact target), and the Q-certificate's non-vacuity at the real rungs stays the data question (at the (12,10) pairing triangle the certificate is infeasible - the section-9 wall in Q dress).</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Block2.lean">
        <h2><span class="tag doc">Lean</span> Block2 Section 9 - The Flatness Theorem</h2>
        <p>The stall-side's proven boundary: under the fractional rungs' pairing premise the support is FLAT (pairRank_flat - every positive weight equals the cap, by the rank-minimal obligated entry), the flat mass is a cap-multiple, and the fractional parity is impossible - so stall_failure_explained_pairing closes with zero sorries yet is UNSATISFIABLE at every fractional rung (the premise self-refutes; the (12,10) data's directed 3-cycle among the three half-weight points is exactly the shape). The charge machinery is banked for the next premise.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/Bridge.lean">
        <h2><span class="tag doc">Lean</span> Bridge - The S0 to S1 Transport</h2>
        <p>BR2 banked: the unconditional eval equivalence, the IFF class match with the junk-DNF slack named, bridge_BR2_rung1 at unbounded width, the G_S1 schema packaging.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/BridgeAc0.lean">
        <h2><span class="tag doc">Lean</span> BridgeAc0 - The AC0 Schema</h2>
        <p>BR3-a banked: the Ac0Circ3 encoding with the two measures pinned, the exact M1-kill (ac0_m1_dead), and the forcing corollaries - the tower shape forced by the kill.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean/blob/main/lean/LeanReceipts/ReceiptA3.lean">
        <h2><span class="tag doc">Lean</span> ReceiptA3 - The A3set Wall Datum</h2>
        <p>The third kernel-refutation: ResistsC (A3set k) 2 is false for every k - the two ON-point cubes are correct on all three canonical points; coherent with BR3-a's onCount > s.</p>
      </a>

      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean">
        <h2><span class="tag data">Repo</span> The Repository</h2>
        <p>The Lean package, the run data, and the record - the same content as this site, in source form.</p>
      </a>

    </div>

    <footer>
      The master derivation record is TETHER_VPVNP_TRANSFER_RECORD.md (record/ in the repository).
      The Lean package builds with `lake build` and the axiom checks print [propext, Quot.sound]
      for every receipt. HARD RULE: no claim of P = NP or P != NP without a ground-certified receipt.
    </footer>
  </div>
</div>
</body>
</html>
"""
Path('index.html').write_text(
    HUB.format(nav=nav('none')),
    encoding='utf-8')
print('index.html written')
