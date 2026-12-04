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
    <p class="hub-sub">The receipt layer of the tether record: a ladder of small statements about SAT and DNF proxy circuits, each either machine-checked in Lean 4 or explicitly priced. 473 stamped runs. Nothing here claims P = NP either way.</p>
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
        <p>All stamped runs: what was found, what was wrong, what would reverse it. Runs 106-473 plus the early lineage.</p>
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
        <p>The harness banks behind the new receipts and rungs: weak_dual_pairs_n10/12/14.json (the dual-window sweeps), d_checker_results.json (the D1/D2/D3 depth-conditional verdicts), d16_analyzer_results.json (the n=16 A-set analyzer), antimult_check.json (the non-vacuity fork), tau_lit_census_rerun.json, pairing_graph_n12s10.json (the (12,10) pairing graph), s2_sweep_results.json (the S2 census: 6 runs at n = 6/8, all WITNESS, the flatten-shadow check clean) and s2_placement.json (the placement analysis: the escape at n = 8, P = 7 &gt; 6) - with the instruments (d_checker, d16_analyzer, antimult_check, weak_dual_pairs, pairing_graph, s2_sweep, s2_placement, weak_dual_receipts_gen) in runs/instruments.</p>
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
