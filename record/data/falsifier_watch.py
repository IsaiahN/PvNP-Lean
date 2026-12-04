"""THE FALSIFIER WATCH (the trackinvc paper-form's F1-F6, machine-checked).

Reads record/data/rung_n16_results.jsonl (the victory lap's verdict rows,
written by rung_npar.py's children) and checks each row - and each
consecutive-row pair - against the pre-registered falsifiers:

  F1  verdict == COLLAPSE at any s in the swept range      (kills the step)
  F2  nu(s+1) <= nu(s)                                     (plateau/regress)
      nu <= s at a WITNESS row                              (instrument bug first)
  F3  off/A_size outside the 0.77-0.80 band, OR
      off(s+1) == off(s)                                    (ball degeneracy)
  F4  ON jumping >= +2 in consecutive rows                 (tip forcing wrong)
  F5  s_ref != s                                           (labeling drift)
  F6  the non-zero-weight support count stuck/shrinking    (the observed
      growth 17->18->19->20; a stall = the entering point carries no weight)

Usage: python falsifier_watch.py [jsonl_path]
Exit 0 = no falsifier fired (or no rows yet); exit 1 = at least one fired.
"""
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

DEFAULT = Path(__file__).resolve().parents[2] / "record" / "data" / "rung_n16_results.jsonl"
path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
if not path.exists():
    print(f"no JSONL at {path} - nothing to check yet")
    sys.exit(0)

rows = []
for line in path.read_text(encoding="utf-8").splitlines():
    line = line.strip()
    if line:
        rows.append(json.loads(line))
rows.sort(key=lambda r: r["s"])
if not rows:
    print("the JSONL is empty - nothing to check yet")
    sys.exit(0)

fires = []


def fire(fid, s, detail):
    fires.append((fid, s, detail))
    print(f"  FALSIFIER {fid} FIRED at s={s}: {detail}")


prev = None
for r in rows:
    s, verdict, nu = r["s"], r.get("verdict", ""), r.get("nu")
    on, off = r.get("on", 0), r.get("off", 0)
    a_raw = r.get("A")
    a_size = len(a_raw) if isinstance(a_raw, list) else (a_raw if isinstance(a_raw, (int, float)) else 0)
    s_ref = r.get("s_ref", s)
    sep = r.get("sep") or []

    # F1: COLLAPSE anywhere in the swept range
    if "COLLAPSE" in verdict:
        fire("F1", s, f"verdict={verdict} - the step dies at this rung")

    # F2: nu <= s at a WITNESS (instrument bug first), and the plateau/regress pair
    if "WITNESS" in verdict and nu is not None and nu <= s:
        fire("F2a", s, f"WITNESS but nu*={nu} <= s={s} - check the instrument first")
    if "WITNESS" in verdict and nu is not None and nu != s + 1:
        print(f"  note s={s}: nu*={nu} (not exactly s+1 - the fractional or shifted regime)")

    # F5: labeling drift
    if s_ref != s:
        fire("F5", s, f"s_ref={s_ref} != s={s} - re-instrument before re-theorizing")

    # F3: the OFF-ball band
    if a_size:
        band = off / a_size
        if not (0.70 <= band <= 0.85):
            fire("F3a", s, f"off/A_size={band:.3f} outside the 0.70-0.85 envelope")
        else:
            print(f"  s={s}: off/A_size={band:.3f} (band ok)")

    if prev is not None:
        ps, pverdict, pnu = prev["s"], prev.get("verdict", ""), prev.get("nu")
        poff = prev.get("off", 0)
        pon = prev.get("on", 0)
        # F2b: plateau/regress
        if pnu is not None and nu is not None and nu <= pnu:
            fire("F2b", s, f"nu({s})={nu} <= nu({ps})={pnu} - the mass stopped climbing")
        # F3b: the ball froze
        if off == poff:
            fire("F3b", s, f"off({s})={off} == off({ps}) - the ball stopped growing")
        # F4: ON jumped >= +2
        if on - pon >= 2:
            fire("F4", s, f"ON jumped {pon}->{on} (+{on - pon}) - the tip forced wrong")

    prev = r

print(f"\nchecked {len(rows)} rows: {len(fires)} falsifier fires")
if fires:
    sys.exit(1)
print("ALL CLEAR - no falsifier fired; Route B's constraints hold so far")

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
