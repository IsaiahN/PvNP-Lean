"""THE SCHEMA-TOLERANCE PATCH (run 493): the recovered rows carry the FULL A-sets
(lists) where the watchers expected counts — the schema fix for both watchers,
via the script-file procedure (the PowerShell inline pitfall's workaround)."""
import sys
sys.stdout.reconfigure(encoding="utf-8")
from pathlib import Path

# ---- fix 1: falsifier_watch.py — the a_size schema handling
p1 = Path(__file__).resolve().parents[2] / "record" / "data" / "falsifier_watch.py"
s1 = p1.read_text(encoding="utf-8")
old1 = 'a_size = r.get("A") or r.get("A_size") or 0'
new1 = '''a_raw = r.get("A")
    a_size = len(a_raw) if isinstance(a_raw, list) else (a_raw if isinstance(a_raw, (int, float)) else 0)'''
if old1 in s1:
    s1 = s1.replace(old1, new1)
    p1.write_text(s1, encoding="utf-8")
    print("falsifier_watch: the a_size schema fix applied")
else:
    print("falsifier_watch: the a_size line not found in the expected form — inspect")

# ---- fix 2: d16_analyzer.py — the F3b format bug (4 args for 3 placeholders)
p2 = Path(__file__).resolve().parents[2] / "PvNP-Lean" / "runs" / "instruments" / "d16_analyzer.py"
s2 = p2.read_text(encoding="utf-8")
old2 = "fire('F3b', s, 'off(%s)=%s == off(%s) - the ball stopped growing' % (s, off, ps, poff))"
new2 = "fire('F3b', s, 'off(%s)=%s == off(%s) - the ball stopped growing' % (s, off, ps))"
if old2 in s2:
    s2 = s2.replace(old2, new2)
    p2.write_text(s2, encoding="utf-8")
    print("d16_analyzer: the F3b format fix applied")
else:
    print("d16_analyzer: the F3b line not found in the expected form — inspect")
