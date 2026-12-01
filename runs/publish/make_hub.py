"""truth_table.html (the per-k trichotomy data as a styled document) and index.html (the hub)."""
from pathlib import Path
import sys
sys.path.insert(0, '.')
from convert_docs import nav, TEMPLATE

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
<p>The fixed-n ladder terminates: past the minimum DNF size for SAT_n every point set is
correctly classified, so each fixed n ends in COLLAPSE. The ladder is a measurement window,
not an ascent.</p>
<h2>The measured table</h2>
"""

body = intro + '<pre style="white-space:pre-wrap">' + tt.replace('<', '&lt;') + '</pre>'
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
    <p class="hub-sub">The receipt layer of the tether record: a ladder of small statements about SAT and DNF proxy circuits, each either machine-checked in Lean 4 or explicitly priced. 190 stamped runs. Nothing here claims P = NP either way.</p>
    <div class="status-banner">
      <span class="q">P = NP ?</span>
      <span class="a">OPEN - actively worked</span>
      <span style="color:var(--text-muted);font-size:0.78rem">no proof exists in either direction in this repository; rungs 1-3 of the ladder are kernel-closed; rung 4 is in progress</span>
    </div>
    <div class="grid">
      <a class="card" href="literature_graph.html">
        <h2><span class="tag map">Map</span> Literature Graph</h2>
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
      <a class="card" href="receipts.html">
        <h2><span class="tag doc">Lean</span> The Receipts</h2>
        <p>Eight kernel-certified receipts and what each one says. The claimed-not-proven frontier is visible by design in Challenge.lean.</p>
      </a>
      <a class="card" href="record.html">
        <h2><span class="tag doc">Record</span> The Derivation Record</h2>
        <p>All stamped runs: what was found, what was wrong, what would reverse it. Runs 106-190 plus the early lineage.</p>
      </a>
      <a class="card" href="census.html">
        <h2><span class="tag doc">Census</span> Theorem Classes</h2>
        <p>The class and rank census over the traversed literature, with the per-run addenda.</p>
      </a>
      <a class="card" href="truth_table.html">
        <h2><span class="tag data">Data</span> The Truth Table</h2>
        <p>The per-k trichotomy: WITNESS, GAP, COLLAPSE. The two leaves are the two receipts; GAP is where we stand.</p>
      </a>
      <a class="card" href="reversers.html">
        <h2><span class="tag data">Data</span> Reversers and Flags</h2>
        <p>The downgrade discipline: conditional implications, agent true-flags, analogies and convergence are filters, never receipts.</p>
      </a>
      <a class="card" href="why.html">
        <h2><span class="tag doc">Why</span> Why This Program Exists</h2>
        <p>The deep why: the toy ladder instead of direct attacks, the machine-checked receipts, the circling discipline, and the part that is just true.</p>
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
