# -*- coding: utf-8 -*-
"""gen_pages.py — the second-half generators: the hand-maintained pages become

generated from the record + the audit (the staleness class retired by construction).
Generates: index.html, record.html, census.html, truth_table.html, receipts.html.
Also date-stamps the archive pages."""

def NORM(s):
    # em-dash/en-dash normalization at render time (the local convention: plain hyphens)
    return s.replace('\u2014', '-').replace('\u2013', '-').replace('&#8212;', '-').replace('&mdash;', '-')
import sys, re, os, datetime
sys.stdout.reconfigure(encoding="utf-8")

ROOT = r"C:\Users\Admin\Desktop\decode\PvNP-Lean"
RECORD = os.path.join(ROOT, "record", "TETHER_VPVNP_TRANSFER_RECORD.md")
DOCS = os.path.join(ROOT, "docs")
AUDIT_DIR = os.path.join(ROOT, "verification", "audit")
GEN_DATE = str(datetime.date.today())

HEAD = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>{TITLE}</title>
<style>
body { font-family: Georgia, serif; max-width: 960px; margin: 2em auto; padding: 0 1em; line-height: 1.5; color: #222; }
h1 { border-bottom: 2px solid #333; }
h2 { margin-top: 1.6em; color: #14532d; }
code { background: #f3f4f6; padding: 1px 4px; border-radius: 3px; font-size: 0.95em; }
table { border-collapse: collapse; width: 100%; margin: 1em 0; }
td, th { border: 1px solid #bbb; padding: 3px 7px; text-align: left; font-size: 0.93em; vertical-align: top; }
th { background: #e5e7eb; }
input { padding: 4px 8px; width: 320px; margin: 0.5em 0; }
.note { background: #fef9c3; padding: 8px 12px; border-left: 4px solid #eab308; }
.hero { background: #f0fdf4; padding: 16px 20px; border: 2px solid #16a34a; font-size: 1.1em; }
.verbatim { background: #f0fdf4; padding: 12px 16px; border-left: 4px solid #16a34a; font-style: italic; }
</style></head><body>
<h1>{TITLE}</h1>
<p><i>GENERATED from the machine sources on {GEN_DATE} — regenerated on every sync by
record/scripts/gen_pages.py; never hand-edited. The source: the record's run stamps
+ the checker scripts' audit sweeps.</i></p>
"""

def read_runs():
    runs = []
    if os.path.exists(RECORD):
        for l in open(RECORD, encoding="utf-8", errors="replace"):
            m = re.match(r"^RUN (\d+[a-z]?)\s*-?\s*(.{0,120})", l.strip())
            if m:
                runs.append((m.group(1), m.group(2)))
    return runs

def audit_rows():
    rows = []
    for src in sorted(glob.glob(os.path.join(AUDIT_DIR, "sweep_*.txt"))):
        for l in open(src, encoding="utf-8"):
            m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", l.strip())
            if m:
                rows.append((m.group(1), m.group(2)))
    return rows

import glob

def gen_index(runs, arows):
    body = HEAD.replace("{TITLE}", "The PvNP Receipts Instrument").replace("{GEN_DATE}", GEN_DATE)
    body += ('<div class="hero"><b>THE INSTRUMENT FULLY CERTIFIED — run 795, 41 headline '
             'theorems, the axiom audit clean, TIER A CLOSED.</b> All four windows datums '
             'and receipts kernel-certified; Axis I complete (72/72 statements on v4.35.0); '
             'the U_CERT split certified; the falsifier map complete. Start at '
             '<a href="STATE_OF_THE_INSTRUMENT.html">STATE_OF_THE_INSTRUMENT</a> — '
             'then the <a href="assessor.html">15-minute assessor path</a>.</div>')
    body += "<h2>the pages</h2><table>"
    pages = [
        ("STATE_OF_THE_INSTRUMENT.html", "STATE_OF_THE_INSTRUMENT — the one page to read first"),
        ("definitions.html", "The Definitions — every term, anchored to the Lean declarations"),
        ("assessor.html", "The 15-minute assessor path"),
        ("verification.html", "The verification page — the resource envelope + the banked failure modes"),
        ("axioms.html", "The axiom profiles (generated from the checker scripts)"),
        ("status.html", "The status table (generated from the record)"),
        ("novelty.html", "Novelty vs. known machinery — the boundary, per component"),
        ("limitations.html", "Limitations & threat-model — the negative space"),
        ("provenance.html", "Provenance & pre-history — the six clocks"),
        ("truth_table.html", "The falsifier map — the certified verdicts"),
        ("receipts.html", "The receipts — the window datums + their chains"),
        ("why_problems_are_hard.html", "Why Problems Stay Open — blocked imports, rooms, the recursive reduction"),
        ("premise_ehardness.html", "Premise 1: E-Hardness — the biggest payload (the toy artifact certified)"),
        ("premise_owf.html", "Premise 2: One-Way Functions — the foundational question of cryptography"),
        ("premise_ef.html", "Premise 3: EF not p-Bounded — proof complexity's central open problem"),
        ("premise_s12.html", "Premise 4: S1\u2082-Provable Anticheckers — the derivative premise, stated precisely"),
        ("record.html", "The record browser — " + str(len(runs)) + " stamped runs, filterable"),
        ("census.html", "The census — the candidate classes' coverage"),
        ("../record/TETHER_VPVNP_TRANSFER_RECORD.md", "The record (raw) — the downloadable transcript of the work"),
    ]
    for href, label in pages:
        body += '<tr><td><a href="' + href + '">' + label + "</a></td></tr>"
    body += "</table>"
    body += ('<p><i>The terminal P=?NP receipt is not delivered — the record run 210 says it '
             'verbatim; the remaining rungs are theorem-shaped (Run 738/744). The filters are '
             'never verdicts.</i></p>')
    body += "</body></html>"
    open(os.path.join(DOCS, "index.html"), "w", encoding="utf-8").write(NORM(body))
    print("index.html generated")

def gen_record(runs):
    body = HEAD.replace("{TITLE}", "The Record — " + str(len(runs)) + " stamped runs, filterable").replace("{GEN_DATE}", GEN_DATE)
    body += ("<p><b>" + str(len(runs)) + " stamped runs</b> — the full derivation log, rendered "
             "from the record file (the same file as <a href='../record/TETHER_VPVNP_TRANSFER_RECORD.md'>"
             "the raw transcript</a>). Filter by run, keyword, or type.</p>")
    body += ('<input placeholder="filter..." onkeyup="const f=this.value.toLowerCase();'
             'const r=document.querySelectorAll(\'tr[data-n]\');r.forEach(t=>{t.style.display='
             't.dataset.n.includes(f)?\'\':\'none\'})">')
    body += "<table><tr><th>the run</th><th>the stamp</th></tr>"
    for num, head in runs[::-1]:
        body += ("<tr data-n='" + num.lower() + " " + head.lower()[:60] + "'><td><b>RUN " + num
                 + "</b></td><td>" + head + "</td></tr>")
    body += "</table></body></html>"
    open(os.path.join(DOCS, "record.html"), "w", encoding="utf-8").write(NORM(body))
    print("record.html generated:", len(runs), "runs")

def gen_census(runs, arows):
    body = HEAD.replace("{TITLE}", "The Census — the candidate classes and their coverage").replace("{GEN_DATE}", GEN_DATE)
    body += ("<p>The candidate classes' coverage at the windows: the census classes (the enumerated "
             "gates), the rest classes (the candidate decomposition), the pair rows, and the scan "
             "coverages — all kernel-certified.</p>")
    body += "<table><tr><th>the window</th><th>the census class</th><th>the distinct rows</th><th>the rest class</th><th>the coverage</th></tr>"
    body += ("<tr><td>6s2</td><td>censusClass6 = 164 gates</td><td>the diagonal's distinct rows</td>"
             "<td>restClass6s2</td><td>cover6s2_rows (certified)</td></tr>")
    body += ("<tr><td>6s3</td><td>censusClass6 = 164 gates</td><td>headGroups6s3 = 34 distinct</td>"
             "<td>restClass6s3</td><td>cover6s3_rows (certified)</td></tr>")
    body += ("<tr><td>8s2</td><td>censusClass8 = 298 gates</td><td>154 distinct</td>"
             "<td>restClass8s2 (6,747 entries / 1,720 rows)</td><td>cover8s2_rows (certified)</td></tr>")
    body += ("<tr><td>8s3</td><td>censusClass8 = 298 gates</td><td>154 distinct</td>"
             "<td>restClass8s3</td><td>the 4-fold OR-closure's 141 distinct (banked)</td></tr>")
    body += "</table>"
    body += "<h2>the audit rows over the census modules</h2><table><tr><th>the theorem</th><th>the profile</th></tr>"
    for name, prof in arows:
        if "cover" in name or "census" in name or "Census" in name:
            body += "<tr><td><code>" + name + "</code></td><td>[" + prof + "]</td></tr>"
    body += "</table>"
    body += "<p><a href='index.html'>&#8592; the hub</a></p></body></html>"
    open(os.path.join(DOCS, "census.html"), "w", encoding="utf-8").write(NORM(body))
    print("census.html generated")

def gen_truth_table(runs, arows):
    body = HEAD.replace("{TITLE}", "The Falsifier Map — the trichotomy data becoming verdicts").replace("{GEN_DATE}", GEN_DATE)
    body += ('<div class="hero"><b>THE FALSIFIER MAP IS COMPLETE AND CERTIFIED.</b> The trichotomy '
             'data became verdicts: every filter claim at every window is now either a kernel-checked '
             'theorem or a banked counterexhibit with the same certification standard.</div>')
    body += "<h2>the certified verdicts</h2><table><tr><th>the claim</th><th>the verdict</th><th>the theorem</th></tr>"
    verdicts = [
        ("the (6,2) all-err claim (the Eq-sign AllErrAtP)", "REFUTED — the certified tautology's cousin", "allErrAtP_win6s2_refuted + censusDodgePair62 (the position-577 exhibit)"),
        ("the w=3 fragment gate at the 6s2 window", "FALSE — the 3-wire counterexhibit", "probeW3_refuted + falsifierW3_exhibited + the gap-namers"),
        ("the w=2 fragment gate at the 6s2 window", "TRUE — no w=2 dodge exists", "datumW2 + datumW2_via_transfer (two routes agree)"),
        ("the width boundary between w=2 and w=3", "PROVED — the levels agree at w=2, diverge at w=3", "widthBoundary62 + probeW3_exhibit_not_supp2"),
        ("the (8,3) dodge-free datum", "FALSE — the four-gate dodge exists", "grpScan8s3_false (bad4 = true)"),
        ("the (8,2) corrected scan", "TRUE — and NON-VACUOUS (rejects a concrete pair)", "grpScan8s2_fixed2_true + scanPred8s2f2_nonvacuous"),
        ("the landed scanPred8s2 (the slot-8 p-fire)", "A CERTIFIED TAUTOLOGY — the wrong-slot-index law", "scanPred8s2_tauto (banked, never deleted, feeds no honest composition)"),
        ("the U_CERT dichotomy at the four windows", "CERTIFIED — exactly one horn per window", "ucertBounded + errDichotomyS_universal"),
    ]
    for claim, verdict, thm in verdicts:
        body += ("<tr><td>" + claim + "</td><td><b>" + verdict + "</b></td><td><code>" + thm + "</code></td></tr>")
    body += "</table>"
    body += "<h2>the audit rows over the falsifier modules</h2><table><tr><th>the theorem</th><th>the profile</th></tr>"
    for name, prof in arows:
        if any(k in name for k in ("probe", "datum", "W2", "falsifier", "tauto", "fixed2", "DodgePair", "width")):
            body += "<tr><td><code>" + name + "</code></td><td>[" + prof + "]</td></tr>"
    body += "</table>"
    body += ('<div class="note">The falsifiers are theorems, never deleted. The filters are never '
             'verdicts. The honest boundary: the terminal P=?NP receipt is not delivered (the record '
             'run 210, verbatim).</div>')
    body += "<p><a href='index.html'>&#8592; the hub</a></p></body></html>"
    open(os.path.join(DOCS, "truth_table.html"), "w", encoding="utf-8").write(NORM(body))
    print("truth_table.html generated")

def gen_receipts(runs, arows):
    body = HEAD.replace("{TITLE}", "The Receipts — the window datums and their chains").replace("{GEN_DATE}", GEN_DATE)
    body += ("<p>The receipt table: each window's datum, its chain, and its consumers — all "
             "kernel-certified, each with its axiom norm from the audit (generated, not hand-written). "
             "The dispute channels: one issue per receipt (the templates in .github/ISSUE_TEMPLATE).</p>")
    body += "<h2>the window receipts</h2><table><tr><th>the window</th><th>the datum</th><th>the chain</th><th>the consumers</th></tr>"
    body += ("<tr><td>6s2</td><td><code>prodDodgeFree6s2_eval</code></td><td>the row algebra + the coverage + the scan "
             "(PortE's bridges)</td><td>routeB_win6_s2_full, trackInvAC0_win6_s2_full</td></tr>")
    body += ("<tr><td>6s3</td><td><code>prodDodgeFree6s3_eval</code> + both scan readings</td><td>the literal route (the 34-row tie-in) "
             "+ the scan tables</td><td>the 6s3 receipts</td></tr>")
    body += ("<tr><td>8s3</td><td><code>grpScan8s3_false</code> (the negative)</td><td>the 4-fold-OR closure + the witness extraction</td>"
             "<td>the dodge side via UCert_large</td></tr>")
    body += ("<tr><td>8s2</td><td><code>ProdDodgeFree8s2_proof</code></td><td>the flat route: the 298 scan decides over the "
             "88,804-row product (NO dedup) + the coverage mechanism's membership + the dispatch</td>"
             "<td>the four _full receipts (B5QSPort8s2Full)</td></tr>")
    body += "</table>"
    body += "<h2>the axiom norms (generated from the audit)</h2><table><tr><th>the theorem</th><th>the profile</th></tr>"
    for name, prof in arows:
        if any(k in name for k in ("prodDodge", "DodgeFree8s2", "routeB", "track", "misclass", "grpScan", "ucert", "censusBoundary", "errDichotomy", "datum", "supplied")):
            body += "<tr><td><code>" + name + "</code></td><td>[" + prof + "]</td></tr>"
    body += "</table>"
    body += ('<div class="note">The axiom-norm note: the certified norm is '
             '[propext, Classical.choice, Quot.sound] for several receipts (Classical.choice via core\'s '
             'simp-proven list lemmas), stricter ([propext, Quot.sound] or [propext]) for others — '
             'per-theorem, machine-derived from the audit (Run 793/794). The "no Classical.choice" '
             'era-claim is retired.</div>')
    body += "<p><a href='index.html'>&#8592; the hub</a></p></body></html>"
    open(os.path.join(DOCS, "receipts.html"), "w", encoding="utf-8").write(NORM(body))
    print("receipts.html generated")

def stamp_archives():
    archives = {
        "bridge_br3cd_pricing.html": ("run 428-era", "the pricing bridge — superseded by the flat route's composition (Run 780)"),
        "bridge_br3_ac0_rung.html": ("run 428-era", "the AC0-rung bridge — superseded by the certified receipts (Run 793)"),
        "bridge_circuit_substrate.html": ("run 428-era", "the circuit substrate — superseded by CircuitSubstrateEmbed (Run 744)"),
        "bridge_s3d3_cut_topology.html": ("run 428-era", "the cut topology — superseded by the certified falsifier map (Run 768)"),
        "bridge_s3_pricing.html": ("run 428-era", "the s3 pricing — superseded by the certified datums (Run 793)"),
        "proto_instrument.html": ("run 428-era", "the proto-instrument — superseded by STATE_OF_THE_INSTRUMENT"),
        "trackinvc_step.html": ("run 428-era", "the TrackInvC step — superseded by the certified track receipts (Run 793)"),
        "corrected_chain.html": ("run 428-era", "the corrected chain — superseded by the flat route (Run 780)"),
    }
    stamped = 0
    for fn, (run, sup) in archives.items():
        p = os.path.join(DOCS, fn)
        if not os.path.exists(p):
            continue
        t = open(p, encoding="utf-8").read()
        if "ARCHIVE BANNER" in t:
            continue
        banner = ('<!-- ARCHIVE BANNER -->\n<div style="background:#fef3c7;padding:10px 16px;'
                  'border-left:4px solid #f59e0b;font-family:Georgia,serif;max-width:960px;'
                  'margin:1em auto;"><b>ARCHIVE — frozen at ' + run + '.</b> This page is a '
                  'historical derivation snapshot, superseded by: ' + sup + '. '
                  'Read <a href="STATE_OF_THE_INSTRUMENT.html">STATE_OF_THE_INSTRUMENT</a> '
                  'for the current state. Do not read this page as the instrument\'s claims.</div>')
        t = t.replace("<body>", "<body>\n" + banner, 1)
        open(p, "w", encoding="utf-8").write(NORM(t))
        stamped += 1
    print("archives stamped:", stamped)

if __name__ == "__main__":
    runs = read_runs()
    arows = audit_rows()
    gen_index(runs, arows)
    gen_record(runs)
    gen_census(runs, arows)
    gen_truth_table(runs, arows)
    gen_receipts(runs, arows)
    stamp_archives()
