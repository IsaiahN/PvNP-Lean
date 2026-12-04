import sys, re
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
from pathlib import Path

p = Path('TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8', errors='replace')
runs = [int(m.group(1)) for m in re.finditer(r'RUN (\d+) - ', s)]
last = runs[-1]
print('record tail last run:', last, '| total headings:', len(runs))

stamp = f'''
RUN {last+1} - SUBAGENT DOCS6 LANDED (this stamp): THE PUBLIC ARTIFACT
REFRESHED through the run-{last} state + THE SYNC-HAZARD VERDICT (the standing
critical check) - THE HUB WAS ~40 RUNS STALE AND THE NEW LANDED MATERIAL IS
NOW CARDED, ADDITIVELY, NOTHING EXISTING TOUCHED. (1) THE HUB REFRESH (runs
474-{last}'s landings since Docs-5): EIGHT new cards - THREE Lean cards:
Block5v (G1: the class-exact upgrade - dag_function_identity, the padding
closure, dag_fn_class_exact: the cert-correct size-(s+1) DAG functions ARE
EXACTLY the <=(s+1)-leaf OR-functions correct on cert; the OrFnDatum supplies
SelDagOne outright at the six sampled windows; per-window class-exact NEVER
uniform), Block5w (the S0 Route B's discharge at the six viable windows - the
finite-class form, the freshness derivation errs_not_in_certD PROVEN never
assumed, the axiom footprint identical to B5C.certInvC_extend's own, the
counterweight full_empty_all, the dodge anatomy kernel-checked
firstErr_dodged_all, the fragile rungs s>=4 named NOT claimed), Block5y (G2:
the forced-leaf structure theorem - g2_forced_iff_rowcheck PROVEN FULLY
GENERAL, g2_forced_leaf_supply FOR EVERY s with the forall-over-s collapse,
the scoped forms OrFnDatumW/SelDagOneW per the pin's scoping finding,
F-G2c exhibited (the support-free form FALSE twice), the windows
kernel-checked, the s=1 wall named and banked g2_s1_wall_6_1/g2_s1_wall_8_1);
FIVE new data cards - the extended DAG census (depth HOLD, notref ABSORBED,
w=3 COLLAPSES at n=5 - the certificate's survival under the sharing
w-DEPENDENT), the G2 leaf pin (13/13 readings reproduce; the scoping finding
- the supply datum <=w-SUPPORT-SCOPED, the support-free clause FALSE at every
window with a cert-correct class; the (6,1) mismatch resolved as derivation
error + truth-table richness), the coupling-relaxed verdict (VERDICT (a): THE
WALL CLOSES - the relaxed form chargeCertQ, per-point 38/38 vs 37/38 exact,
the boundary reading upgraded non-vacuous), the NAT-premise verdict (THE
NAT-PREMISE BINDS 29/29, 0 SLACK-OPEN; the stall edge EXACTLY ONE MASS-UNIT
above the attainable top; the hfrac split 6/29 rung-selective by arithmetic,
never a premise defect), the reduced n16-pairwise (the A-set-level form: s=1
DODGED both families, the deep rungs leaning-erring NEVER FULLY DECIDED -
OUT-OF-SCOPE at all 27 deep rows; F-A2 fails at exactly one row, 16-bit s=8;
NO 3^16 enumeration; does not gate step 3); the data-banks card extended
(g2_leaf_pin + g2_leaf_pin_windows, coupling_relaxed_verdict .json+.md,
nat_premise_rungs, n16_pairwise_areduced, dag_census_ext joining the banks;
the instruments g2_leaf_pin_rerun, finalize_g2_leaf_pin, nat_premise_rungs,
n16_pairwise_areduced, dag_census_ext added); two stale in-flight mentions
corrected in existing cards (Block5v landed, dag_census_ext banked) - the
additive discipline otherwise: every existing card's text unchanged. (2) THE
PAPER-FORMS CHECKED: no new bridge_*_paper_form.md since Docs-5 (the latest
is the cut/topology form, already paged at Docs-4) - NO page added. (3) THE
COUNTS REFRESHED: {last+1} stamped runs on the hub; the record card's range
106-{last+1}. (4) THE LANES LEFT UNTOUCHED per the in-flight discipline:
Block5q (S2-ROUTEB, compiling), Block5x (the frontier receipts, the
per-section compile cycling - its file on disk is the crash-resilient
artifact, uncarded), Block5z (the DNF-loads emission, spawned run 551),
Block5aa (the s=1 wall's kernel forms, spawned run 552) - none carded, none
touched. (5) THE SYNC-HAZARD VERIFICATION (the standing critical check): the
workspace master rung_npar.py carries BOTH OOM guards - the RUN-529
(_build_covers_with_retry + the _build_covers defs) AND the integer_cover
body's guarded call + packing_lp's own guarded build - PLUS the run-469/
run-486/greedy-first/cover-cause patches, the OUTPATH literal retired; the
repo copy BYTE-IDENTICAL to the master; py_compile clean. THE VERDICT: no
wipe found this pass - the guards held through the runs 524-{last} window
(the run-535/537 restoration is intact in both copies). (6) THE DASH SCRUB:
the coupling_relaxed_verdict bank's em-dashes scrubbed in the master copies
(the render converter strips them at display; the bank itself now dash-free
like every other bank, mirrored on publish). (7) verify_docs_556.py (the
pass's verifier, named for the spawn run): the page structure, the hrefs,
zero dashes in the new content, the byte-exact repo matches, the OOM-guard
markers + the OUTPATH literal check + the master/repo byte-match - ALL OK.
- No P vs NP claim. Circle unchanged.
'''

assert f'RUN {last+1} -' not in s, f'RUN {last+1} already stamped'
if not s.endswith('\n'):
    s += '\n'
p.write_text(s + stamp, encoding='utf-8')
print(f'RUN {last+1} appended, new length:', len(s + stamp))
