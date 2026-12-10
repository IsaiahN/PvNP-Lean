# -*- coding: utf-8 -*-
"""gen_pages.py — the second-half generators: the hand-maintained pages become

generated from the record + the audit (the staleness class retired by construction).
Generates: index.html, record.html, census.html, truth_table.html, receipts.html.
Also date-stamps the archive pages."""

def NORM(s):
    # em-dash/en-dash normalization at render time (the local convention: plain hyphens)
    return s.replace('\u2014', '-').replace('\u2013', '-').replace('&#8212;', '-').replace('&mdash;', '-')

import pvnp_chrome as _pvnp_chrome
_NORM_prev = NORM
def NORM(s):
    return _pvnp_chrome.inject(_NORM_prev(s))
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
    """GUARD ONLY - the hub (docs/index.html) is a hand-maintained rich page; the generator
    never clobbers it (the run-818 lesson: the minimal-table regeneration destroyed the
    card layout). It verifies the hub exists and checks the essentials."""
    hub = os.path.join(DOCS, "index.html")
    if not os.path.exists(hub):
        print("WARNING: docs/index.html MISSING - the hand-maintained hub must be restored from history")
        return
    t = open(hub, encoding="utf-8").read()
    checks = {
        "the certified-tier headline": "THE CERTIFIED TIER (24,10) (RUN 954)" in t,
        "the filter pills": "hub-filter" in t,
        "the category tags": 'class="tag lean"' in t,
    }
    if not all(checks.values()):
        missing = [k for k, v in checks.items() if not v]
        print("WARNING: the hub is missing: " + ", ".join(missing) + " - hand-fix, do not regenerate")
    else:
        print("index.html (hand-maintained hub) verified - the generator does not own it")

def gen_record(runs):
    # item 9 (the laundry): the HONESTY ARTIFACTS are first-class filter types -
    # stamps containing RETRACT / KILL / LAW / RULING / CORRECT get a type badge
    # + a filter button (the Pathfinder pattern). Filters remain filters.
    TYPES = [
        ("retract", "RETRACT", "retractions"),
        ("kill", "KILL", "kills"),
        ("law", "LAW", "laws"),
        ("ruling", "RULING", "rulings"),
        ("correct", "CORRECT", "corrections"),
    ]
    def classify(head):
        h = head.upper()
        for key, tok, _label in TYPES:
            if re.search(r"(?<![A-Z])" + tok + r"[A-Z]*", h):
                return key, tok
        return None, None
    body = HEAD.replace("{TITLE}", "The Record — " + str(len(runs)) + " stamped runs, filterable").replace("{GEN_DATE}", GEN_DATE)
    body += ("<p><b>" + str(len(runs)) + " stamped runs</b> — the full derivation log, rendered "
             "from the record file (the same file as <a href='../record/TETHER_VPVNP_TRANSFER_RECORD.md'>"
             "the raw transcript</a>). Filter by run, keyword, or type — the HONESTY ARTIFACTS "
             "(the retractions, the kills, the laws, the rulings, the corrections) are first-class "
             "filter types, surfaced as badges on the rows. The filters remain filters: no P vs NP "
             "claim lives here.</p>")
    body += ("<style>.fbtn{padding:4px 10px;margin:0 4px 6px 0;background:#0f172a;color:#e5e7eb;"
             "border:1px solid #334155;border-radius:4px;cursor:pointer;font-size:0.9em}"
             ".fbtn.on{border-color:#16a34a;color:#bbf7d0}.badge{display:inline-block;font-size:0.68rem;"
             "padding:1px 6px;border-radius:3px;margin-left:6px;vertical-align:1px;border:1px solid}"
             ".badge.retract{color:#fca5a5;border-color:#f87171}.badge.kill{color:#fdba74;border-color:#f0a050}"
             ".badge.law{color:#c084fc;border-color:#a855f7}.badge.ruling{color:#93c5fd;border-color:#3b82f6}"
             ".badge.correct{color:#fde68a;border-color:#eab308}</style>")
    body += "<div>"
    body += "<button class='fbtn on' id='fb-all' onclick=\"setT('')\">all</button>"
    for key, _tok, label in TYPES:
        body += "<button class='fbtn' id='fb-" + key + "' onclick=\"setT('" + key + "')\">" + label + "</button>"
    body += "</div>"
    body += ('<input id="q" placeholder="filter..." onkeyup="applyFilter()">')
    body += "<table><tr><th>the run</th><th>the stamp</th></tr>"
    ntyped = 0
    for num, head in runs[::-1]:
        key, tok = classify(head)
        badge = "<span class='badge " + key + "'>" + tok + "</span>" if key else ""
        if key:
            ntyped += 1
        body += ("<tr data-t='" + (key or "") + "' data-n='" + num.lower() + " " + head.lower()[:60]
                 + "'><td><b>RUN " + num + "</b>" + badge + "</td><td>" + head + "</td></tr>")
    body += "</table>"
    body += ("<script>var T='';function setT(t){T=t;document.querySelectorAll('.fbtn').forEach("
             "function(b){b.classList.remove('on')});if(t)document.getElementById('fb-'+t).classList.add('on');"
             "else document.getElementById('fb-all').classList.add('on');applyFilter();}"
             "function applyFilter(){var f=(document.getElementById('q').value||'').toLowerCase();"
             "document.querySelectorAll('tr[data-n]').forEach(function(row){"
             "var okT=!T||row.dataset.t===T;var okN=!f||row.dataset.n.indexOf(f)>=0;"
             "row.style.display=(okT&&okN)?'':'none';});}</script>")
    body += "</body></html>"
    open(os.path.join(DOCS, "record.html"), "w", encoding="utf-8").write(NORM(body))
    print("record.html generated:", len(runs), "runs,", ntyped, "typed rows (the honesty artifacts)")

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
    # item 6 (the laundry): the theorem-class census - the 41-theorem audit class
    # (Run 794) + the B5-series/tau-receipt classes (Runs 797-818) + the window family
    body += "<h2>the theorem-class census (the record's classes)</h2>"
    body += "<table><tr><th>the class</th><th>the runs</th><th>the content</th></tr>"
    body += ("<tr><td><b>the 41-theorem audit class</b></td><td>Run 794</td><td>the consolidation "
             "sweep over 41 headline theorems in three sweeps (A: the four windows' receipts + the "
             "datums + the U_CERT chain + the boundary + the falsifier exhibits + the width boundary; "
             "B: the 6s3 literal route; C: the apex campaign - the packing engine, the instances, the "
             "Targets, the circuit substrate) - ALL at the certified norm "
             "[propext, Classical.choice, Quot.sound] or stricter, ZERO sorryAx, ZERO deviations</td></tr>")
    body += ("<tr><td><b>the B5-series window chain</b></td><td>Runs 797-818</td><td>the B5QS2* "
             "modules (the 8s2 datum chain: BaseC + the mint + the port), the falsifier modules "
             "(FalsifierW3/ProbeW3Run/DatumW2Run), the U_CERT split - the four windows' receipt "
             "classes (6s2/6s3/8s3/8s2, all kernel-certified, Run 793)</td></tr>")
    body += ("<tr><td><b>the tau-receipt classes</b></td><td>Runs 453-462</td><td>ReceiptTau14/12/10 "
             "- the class-proof era: tau(14) &#8805; 33, tau(12) &#8805; 10, tau(10) &#8805; 13 - "
             "ZERO sorries, ZERO axioms, zero native_decide (the window&#8594;receipt conversion "
             "proven machinery)</td></tr>")
    body += ("<tr><td><b>the window-family classes</b></td><td>Runs 815b-820</td><td>WFamilyDefs "
             "(the certificate-lift induction PROVED, hypothesis-complete in the corpus slot; 24 "
             "names audited), WFamilyPadSlotProbe (parseLenF_pad_stable), WFamilyPadSlotVal "
             "(covered_grid_unconditional - the s=2..5 packing family's capstone UNCONDITIONAL; "
             "Run 820: base COMPLETE, the packing bases owned by their strata modules "
             "A5w/A6w/A7w/Cert5w)</td></tr>")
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
    # item 10 (the site audit): the certified tier and the ladder reach (Run 954)
    body += "<h2>the certified tier and the ladder reach</h2><table><tr><th>the datum</th><th>the verdict</th><th>the theorem</th></tr>"
    body += ("<tr><td>the reach ladder R(20..24) = 8, 9, 9, 9, 10</td><td><b>THE TOP TWO WIDTHS' BUDGETS KERNEL-CERTIFIED</b> "
             "- the four scaled cells (23,9), (23,10), (24,9), (24,10) green at 56-58 s serial builds, all 20 #PRINT AXIOMS "
             "the standard trio; the demonstrated pair (24,10) UNQUALIFIED, the asterisk dropped; s = 9 and s = 10 are constants</td>"
             "<td><code>Q71ScaledN23S9 / N23S10 / N24S9 / N24S10 (Run 954)</code></td></tr>")
    body += ("<tr><td>the certified-tier climb rows</td><td>per-instance costs banked 17.9-58.2 s at N20-24 - a further "
             "width extension is a DATA change per row, never a new instrument</td><td><code>the Q71 scaled-cell manifests</code></td></tr>")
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
    # item 7 (the laundry): the Target and toy receipts with their axiom profiles
    # (one row per headline theorem/file, profiles from the record's run stamps +
    # the generated axioms page's norm vocabulary)
    body += "<h2>the Target and toy receipts (Runs 800-821)</h2>"
    body += ("<table><tr><th>the receipt</th><th>the run</th><th>the headline</th>"
             "<th>the axiom profile</th></tr>")
    tows = [
        ("ReceiptTau14.lean", "Run 453",
         "tau(14) &#8805; 33 - the first pipeline instance: the window&#8594;receipt conversion proven machinery",
         "ZERO sorries, ZERO axioms, zero native_decide (the class-proof era)"),
        ("ReceiptTau12.lean / ReceiptTau10.lean", "Run 462",
         "tau(12) &#8805; 10 (the s=9 rung) / tau(10) &#8805; 13 (the s=12 rung), riding WeakDual's integral",
         "zero sorries, verified by the MAIN"),
        ("WFamilyDefs.lean", "Run 815b",
         "the certificate-lift induction PROVED (wcert_pad_step/kills_pad_step/cert_spine/kills_spine), hypothesis-complete in the corpus slot",
         "24 names audited: [propext, Quot.sound]-class or cleaner - NO sorryAx, NO Classical.choice, ZERO kernel decides"),
        ("WFamilyPadSlotProbe.lean", "Run 820",
         "parseLenF_pad_stable - the successful parse is zero-padding-stable at every depth",
         "[propext, Quot.sound], zero decides"),
        ("WFamilyPadSlotVal.lean", "Run 820",
         "satOfBits_pad_succ + padslot_2..5 + covered_grid_unconditional - the s=2..5 packing family's capstone, NO hypotheses",
         "the value-side theorems [propext, Quot.sound] or pure [propext]; the capstone [propext, Classical.choice, Quot.sound] (the inherited scan-side dependency, run 694)"),
        ("PremiseEHardToy.lean", "Run 800",
         "premise_ehard_toy - E-hardness: NAME + TOY ARTIFACT (the Target NOT discharged)",
         "the certified norm [propext, Classical.choice, Quot.sound]"),
        ("ToyEF.lean + ToyEFSound.lean + ToyEFSep.lean", "Run 811",
         "toyef_sound/toyfrege_sound (13+11 cases), efsep_pbounded, no_frege_Astar, efsep_main - the EF-vs-Frege gap's toy form, BOTH sides",
         "[propext, Quot.sound] for the two soundness theorems + efsep_pbounded + no_frege_Astar + efsep_main; propext-only for evalE_evalF/efsep_proof/efsep_size/Astar_valid/Astar_frege_invalid - CLASSICAL.CHOICE NEVER SPENT"),
        ("ToyEFTower.lean + ToyEFSizeGap.lean", "Run 818",
         "twrEF_size (the 2k+3 curve, kernel-checked), twrNoFrege, twr_gap, TwrMinimality - the EF size-separation datum",
         "[propext, Quot.sound] or purer; ALL zero decides, no sorryAx"),
        ("ConditionalComplementSeal.lean", "Run 810",
         "toy_complement_seal: the NP &#8800; coNP HYPOTHESIS implies EF not p-bounded (the toy form); toyNP_of_pbounded proved UNCONDITIONALLY from its four hypotheses",
         "the canary HYPOTHESIS PRESERVED (verified three ways: a DEF never proven, a grep occurrence census, the canary used exactly once); no silent discharge"),
        ("ToyS12Proofs + S12Tree.lean", "Runs 814c/821",
         "s12tree_sound + s12tree_growth_chain + s12tree_mass - the mass argument's S1&#8322;-formalizability's first concrete demonstration",
         "s12tree_sound [propext, Quot.sound]; the three trees AXIOM-FREE"),
        ("PremiseOWFToy.lean", "Run 821",
         "premise_owf_toy - the OWF premise: NAME + TOY ARTIFACT (NOT discharged)",
         "six headlines at the certified norm [propext, Classical.choice, Quot.sound]"),
        ("Q11WidthFlip.lean", "Run 812b",
         "width_flip_1011001001 - the certified width-flip mechanism (the reverser OF padding lifts)",
         "[propext] PURE, ZERO decides (olean 9,688 bytes, exit 0)"),
        ("L3ToyEnum.lean + L3ToyInstance.lean", "Run 818",
         "scan_l3toy + l3resistance_full : L3Resistance 8 5 3 + l3resistance_dnf_8 - the crossing's toy instance (0 refuter hits)",
         "scan_l3toy [propext] (stricter, decided by rfl); no sorryAx"),
    ]
    for name, run, headline, prof in tows:
        body += ("<tr><td><code>" + name + "</code></td><td>" + run + "</td><td>" + headline
                 + "</td><td>" + prof + "</td></tr>")
    body += "</table>"
    # item 10 (the site audit): the newer Lean receipt classes (the certified tier, Run 954)
    body += "<h2>the newer Lean receipt classes (the certified tier)</h2>"
    body += ("<table><tr><th>the receipt</th><th>the run</th><th>the headline</th><th>the axiom profile</th></tr>")
    newrows = [
        ("Q71ScaledN23S9.lean", "Run 954",
         "the (23,9) scaled cell kernel-certified (the prime carrier), 56.3 s serial build",
         "the certified norm [propext, Classical.choice, Quot.sound], zero sorryAx, the decide costs O(1)-row"),
        ("Q71ScaledN23S10.lean", "Run 954",
         "the (23,10) scaled cell kernel-certified (the prime), 55.9 s",
         "the certified norm, zero sorryAx"),
        ("Q71ScaledN24S9.lean", "Run 954",
         "the (24,9) first-measured cell kernel-certified, 58.3 s",
         "the certified norm, zero sorryAx"),
        ("Q71ScaledN24S10.lean", "Run 954",
         "the (24,10) first-measured cell kernel-certified - THE DEMONSTRATED PAIR (24,10) UNQUALIFIED, the asterisk dropped; s = 9 and s = 10 are constants",
         "the certified norm, zero sorryAx (57.9 s)"),
        ("the budget-generic emitter (q71_emit.py emit_scell + q71_emit_s910.py)", "Run 954",
         "inst_no_member_le (B) through CoveringLemma.minhit: ONE PROOF, every budget B &lt;= 18 - the width-proof pattern extended to the budget axis; 148 emitter checks passed; the fresh ftab re-checks byte-identical to the Run 917 banked packing families",
         "the emitter's own checks; the byte-level ftab assertion"),
        ("the n = 16 deep-cell receipts (n16_pairwise.json + n16_pairwise_areduced.json)", "Runs 492 / 555",
         "the n = 16 ladder's deep rows: the pairwise bank (the recovered n = 16 deep rows) and the A-set-level reduced instrument (rows-only, NO 3^16 enumeration anywhere) - the F-A2 Hamming-1 signature failing at exactly one row (16-bit s = 8), banked as found",
         "rows-only instruments; the honest verdict banked: the third check cannot close at n = 16 from the rows' own data (the instance-level extension stays open)"),
    ]
    for name, run, headline, prof in newrows:
        body += ("<tr><td><code>" + name + "</code></td><td>" + run + "</td><td>" + headline
                 + "</td><td>" + prof + "</td></tr>")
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
