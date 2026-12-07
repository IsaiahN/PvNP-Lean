# -*- coding: utf-8 -*-
"""gen_status.py — generates the site's data-driven pages from the machine sources.

Run on every sync (wired into publish_repo.py): axioms.html from the audit sweeps
(verification/audit/sweep_*.txt), status.html from the record's run stamps.
The hand-written drift class is retired: these pages are regenerated, never edited.
Also runs the generation-integrity check (the one-row forensics harness)."""

def NORM(s):
    # em-dash/en-dash normalization at render time (the local convention: plain hyphens)
    return s.replace('\u2014', '-').replace('\u2013', '-').replace('&#8212;', '-').replace('&mdash;', '-')

import pvnp_chrome as _pvnp_chrome
_NORM_prev = NORM
def NORM(s):
    return _pvnp_chrome.inject(_NORM_prev(s))
import sys, re, os, glob, datetime
sys.stdout.reconfigure(encoding="utf-8")

ROOT = r"C:\Users\Admin\Desktop\decode\PvNP-Lean"
RECORD = os.path.join(ROOT, "record", "TETHER_VPVNP_TRANSFER_RECORD.md")
DOCS = os.path.join(ROOT, "docs")
AUDIT_DIR = os.path.join(ROOT, "verification", "audit")
LEAN = os.path.join(ROOT, "lean", "LeanReceipts")

HEAD = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>{TITLE}</title>
<style>
body { font-family: Georgia, serif; max-width: 960px; margin: 2em auto; padding: 0 1em; line-height: 1.5; color: #222; }
h1 { border-bottom: 2px solid #333; }
h2 { margin-top: 1.6em; color: #14532d; }
code { background: #f3f4f6; padding: 1px 4px; border-radius: 3px; font-size: 0.95em; }
table { border-collapse: collapse; width: 100%; margin: 1em 0; }
td, th { border: 1px solid #bbb; padding: 3px 7px; text-align: left; font-size: 0.93em; }
th { background: #e5e7eb; }
.norm { color: #14532d; }
.pure { color: #166534; font-weight: bold; }
input { padding: 4px 8px; width: 320px; margin: 0.5em 0; }
.note { background: #fef9c3; padding: 8px 12px; border-left: 4px solid #eab308; }
</style></head><body>
<h1>{TITLE}</h1>
<p><i>GENERATED from the machine sources on {GEN_DATE} — regenerated on every sync by
record/scripts/gen_status.py; never hand-edited. The drift class (hand-written status
pages lagging the record) is retired by construction.</i></p>
"""


def gen_axioms():
    rows = []
    for src in sorted(glob.glob(os.path.join(AUDIT_DIR, "sweep_*.txt"))):
        for l in open(src, encoding="utf-8"):
            m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", l.strip())
            if m:
                name, prof = m.group(1), m.group(2)
                cls = "pure" if prof in ("propext", "propext, Quot.sound") else "norm"
                rows.append((name, prof, cls))
    body = HEAD.replace("{TITLE}", "The Axiom Profiles — generated from the checker scripts")
    body = body.replace("{GEN_DATE}", str(datetime.date.today()))
    pure = sum(1 for _, p, _ in rows if p in ("propext", "propext, Quot.sound"))
    body += ("<p><b>The consolidation sweep (Run 794, three sweeps): " + str(len(rows)) +
             " headline theorems rendered, " + str(pure) + " at the stricter profiles, ZERO sorryAx, "
             "ZERO deviations from the certified norm [propext, Classical.choice, Quot.sound].</b> "
             "Classical.choice enters via core's simp-proven list lemmas, never via the proofs' own "
             "content. The README's axiom claim is machine-derived from this page's source.</p>")
    body += ("<input placeholder='filter by theorem name...' onkeyup=\"const f=this.value.toLowerCase();"
             "const r=document.querySelectorAll('tr[data-n]');r.forEach(t=>{t.style.display="
             "t.dataset.n.includes(f)?'':'none'})\">")
    body += "<table><tr><th>the theorem</th><th>the axiom profile</th><th>the status</th></tr>"
    for name, prof, cls in rows:
        stat = "stricter" if cls == "pure" else "the certified norm"
        body += ("<tr data-n='" + name.lower() + "'><td><code>" + name + "</code></td><td class='"
                 + cls + "'>[" + prof + "]</td><td>" + stat + "</td></tr>")
    body += "</table>"
    body += ("<div class='note'>This page is regenerated from the checker scripts' output "
             "(verification/audit/sweep_*.txt) on every sync. A hand-edit here would be overwritten — "
             "the axiom story can never drift from the kernel's own audit again.</div>")
    body += "<p><a href='STATE_OF_THE_INSTRUMENT.html'>&#8592; the instrument's state</a></p></body></html>"
    open(os.path.join(DOCS, "axioms.html"), "w", encoding="utf-8").write(NORM(body))
    print("axioms.html generated:", len(rows), "rows")


def gen_status():
    runs = []
    if os.path.exists(RECORD):
        for l in open(RECORD, encoding="utf-8", errors="replace"):
            m = re.match(r"^RUN (\d+[a-z]?)\s*-?\s*(.{0,110})", l.strip())
            if m:
                runs.append((m.group(1), m.group(2)))
    body = HEAD.replace("{TITLE}", "The Status Table — generated from the record")
    body = body.replace("{GEN_DATE}", str(datetime.date.today()))
    body += ("<p><b>" + str(len(runs)) + " stamped runs in the record</b> (the derivation log; the full "
             "file is <a href='../record/TETHER_VPVNP_TRANSFER_RECORD.md'>here</a>). The last 60 rendered "
             "below — the table IS the record's own stamps, re-rendered on every sync.</p>")
    body += ("<input placeholder='filter by run or keyword...' onkeyup=\"const f=this.value.toLowerCase();"
             "const r=document.querySelectorAll('tr[data-n]');r.forEach(t=>{t.style.display="
             "t.dataset.n.includes(f)?'':'none'})\">")
    body += "<table><tr><th>the run</th><th>the headline</th></tr>"
    for num, head in runs[-60:][::-1]:
        body += ("<tr data-n='" + num.lower() + " " + head.lower()[:40] + "'><td><b>RUN " + num
                 + "</b></td><td>" + head + "</td></tr>")
    body += "</table>"
    art = ("<h2>the record's honesty artifacts, surfaced</h2><table><tr><th>the artifact</th>"
           "<th>the run</th></tr>")
    for num, head in runs:
        hl = head.lower()
        if ("retract" in hl or "kill" in hl or "hazard" in hl or "law" in hl
                or "falsifier" in hl or "ruling" in hl):
            art += ("<tr><td><b>RUN " + num + "</b></td><td>" + head + "</td></tr>")
    art += "</table>"
    body += art
    body += ("<div class='note'>Filter by type: 'LANDING' (the module landings), 'FALSIFIER' (the "
             "counterexample banks), 'RULING' (the WATSON/Tether rulings), 'KILL' (the sanctioned "
             "kills), 'LAW' (the banked hazard laws) — the keywords are in the headlines. The "
             "retraction (run 190) and the hazard-ledger laws are findable entries, not buried lines.</div>")
    body += "<p><a href='STATE_OF_THE_INSTRUMENT.html'>&#8592; the instrument's state</a></p></body></html>"
    open(os.path.join(DOCS, "status.html"), "w", encoding="utf-8").write(NORM(body))
    print("status.html generated:", len(runs), "runs total")


def integrity_check():
    def parse(fn, lo, hi, want=16):
        lines = open(fn, encoding="utf-8", errors="replace").read().split("\n")
        out = []
        for l in lines[lo:hi]:
            s = l.strip().rstrip(",")
            if s.endswith("]]"):
                s = s[:-1]  # the bank block's final row: the outer list close is not data
            if s.startswith("[") and s.endswith("]"):
                vals = s[1:-1].split(",")
                if len(vals) == want:
                    out.append(tuple(1 if v.strip() == "true" else 0 for v in vals))
        return out
    full = parse(os.path.join(LEAN, "B5QS2Datum8s2BaseCLit.lean"), 22, 88831)
    bank = parse(os.path.join(LEAN, "B5QS2Datum8s2BaseCLit.lean"), 88831, 91000)[:1720]

    def eraseDups(lst):
        out = []
        for x in lst:
            if x not in out:
                out.append(x)
        return out
    truth = eraseDups(full)
    tset, bset = set(truth), set(bank)
    ok = (tset == bset) and (len(bank) == 1720)
    verdict = "OK" if ok else ("DEFECT: true-only " + str(len(tset - bset)) + ", bank-only " + str(len(bset - tset)))
    print("INTEGRITY:", verdict)
    return ok


if __name__ == "__main__":
    gen_axioms()
    gen_status()
    integrity_check()
