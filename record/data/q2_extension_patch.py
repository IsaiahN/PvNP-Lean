"""THE Q2 REVERSAL EXTENSION PATCH (run 492): the falsifier_watch's D-check
for the constructive route's reversal test. The PowerShell pitfall workaround:
the edit rides this script file, not an inline -c string."""
import sys
sys.stdout.reconfigure(encoding="utf-8")
from pathlib import Path

p = Path(__file__).resolve().parents[2] / "record" / "data" / "falsifier_watch.py"
s = p.read_text(encoding="utf-8")

if "Q2 REVERSAL" in s:
    print("already patched")
    sys.exit(0)

# find the tail: the last sys.exit(0) in the main block
j = s.rfind("sys.exit(0)")
assert j > 0, "the tail not found"

addition = '''
# ---- THE Q2 REVERSAL EXTENSION (run 492): the constructive route's reversal test ----
# a window where the loop's errs point fails to yield a valid (s+1)-certificate.
# the empirical form on the rows:
#   (i)  each rung's A-set must be non-degenerate (ON > 0 and OFF > 0 - the mixed structure),
#   (ii) the A-set's size must grow across the rungs (the trajectory datum),
# a violation = the reversal datum (the loop's errs point failed to yield a valid certificate).
def q2_reversal_checks(rows):
    fires = []
    prev = None
    for r in sorted(rows, key=lambda x: x["s"]):
        s_ = r["s"]
        a = r.get("A") or []
        on = sum(1 for x in a if x.count("1") > 0 and True) if a else 0
        # the ON/OFF classification: reuse the banked T-model via the row's own on/off fields
        on = r.get("on", 0)
        off = r.get("off", 0)
        if a and (on == 0 or off == 0):
            fires.append(("Q2a", s_, f"degenerate A-set: ON {on} OFF {off} - the mixed-structure datum failed"))
        if prev is not None:
            pa = prev.get("A") or []
            if len(a) <= len(pa):
                fires.append(("Q2b", s_, f"A-size did not grow vs the prior rung ({len(a)} <= {len(pa)}) - the growth-validity datum failed"))
        prev = r
    return fires

if rows:
    print()
    print("THE Q2 REVERSAL CHECKS:")
    q2f = q2_reversal_checks(rows)
    for fid, s_, detail in q2f:
        print(f"  Q2-FIRED at s={s_}: {detail}")
    if not q2f:
        print("  Q2 CLEAR - the growth-validity datum holds on all rows")
    if q2f:
        sys.exit(1)

print("Q2 COMPLETE - no reversal datum")
sys.exit(0)
'''

s2 = s[:j] + addition
p.write_text(s2, encoding="utf-8")
print("the Q2 extension appended before the final exit")
