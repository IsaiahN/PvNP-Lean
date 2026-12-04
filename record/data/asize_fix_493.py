"""THE A_SIZE SCHEMA FIX (run 493, second pass): the falsifier_watch's a_size
handling for the recovered rows' full A-sets."""
import sys
sys.stdout.reconfigure(encoding="utf-8")
from pathlib import Path

p = Path(__file__).resolve().parents[2] / "record" / "data" / "falsifier_watch.py"
s = p.read_text(encoding="utf-8")

old = 'on, off, a_size = r.get("on", 0), r.get("off", 0), r.get("A") or r.get("A_size") or 0'
new = ('on, off = r.get("on", 0), r.get("off", 0)\n'
       '    a_raw = r.get("A")\n'
       '    a_size = len(a_raw) if isinstance(a_raw, list) else (a_raw if isinstance(a_raw, (int, float)) else 0)')

if old in s:
    s = s.replace(old, new)
    p.write_text(s, encoding="utf-8")
    print("the a_size schema fix applied")
else:
    print("the line not found — inspect the file")
