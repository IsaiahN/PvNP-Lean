import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("record/data/tier2_translation_audit.md")
s = p.read_text(encoding="utf-8")

old = """### F-T2-07 \u00b7 the Tseitin anti-correlation (proof-hardness \u22a5 circuit-hardness, per family)
- **The check:** on the toy's families (the shape catalogs at n=12/14): the
  certificate-width proxy (the family's packing/\u03bd*-side presence) against the
  DNF-size proxy (the family's entry offset / min-term demand) \u2014 the anti-correlation
  is a per-family regularity prediction, testable on the persisted shape-entry table.
- **Cost:** an analysis pass over `track2_shape_entries.json` + the rung records.
- **Verdict: READY \u2014 rides the same data the rule-confirm used.**

### F-T2-08 \u00b7 the BSW one-directional predictor (constructive certificates \u2192 circuit-easiness)
- **The check:** the same family data as F-T2-07, the one-directional prediction:
  constructive-certificate families predict DNF-easiness nearby; a family hard on the
  DNF side with only constructive certificates would FALSIFY the translation.
- **Verdict: READY \u2014 joint with F-T2-07 (one analysis pass, two filters).**"""

new = """### F-T2-07 \u00b7 the Tseitin anti-correlation \u2014 DOWNGRADED TO GROUP D (run 319)
- **The honest outcome of the proxy design:** the anti-correlation
  (proof-hard \u27fa circuit-easy) needs family-DIVERSE data \u2014 families where the two
  sides diverge. The toy's families are all SAT_n-encodings, and the run-241
  lockstep observation shows the toy's two sides DID NOT diverge at n=12 \u2014 the toy
  can verify the COUPLING (the lockstep), not the anti-correlation. The check
  needs a family-diverse generator (Tseitin-style toy families) \u2014 a named build.
- **Verdict: GROUP D \u2014 the family-diverse generator is the named instrument.**

### F-T2-08 \u00b7 the BSW one-directional predictor \u2014 consistent, no discriminating instance
- **The honest outcome:** the toy's certificates ARE constructive (the A-sets are
  explicit, the selection is poly-time per candidate) and the DNF-side tracks
  (the \u03bd* record) \u2014 the implication's toy-side is satisfied structurally. The
  FALSIFIER (a DNF-hard family with only constructive certificates) has no toy
  instance yet; it fires only on the family-diverse ground (F-T2-07's instrument).
- **Verdict: CONSISTENT \u2014 the discriminating instance awaits the generator.**"""

assert old in s, "old block not found"
s = s.replace(old, new)
# the bottom line: adjust the count
s = s.replace("**2+1 filters are data-checkable NOW** (F-T2-07/08 jointly, F-T2-09's harness) \u2014\nthey are the next light items.",
              "**1 filter is data-checkable NOW** (F-T2-09's harness) \u2014 the next light\nitem; F-T2-07/08 moved to Group D on the proxy-design honesty (run 319).")
p.write_text(s, encoding="utf-8")
print("audit updated; F-T2-07 downgraded to Group D")
