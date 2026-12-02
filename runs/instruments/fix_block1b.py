import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")

old = "        \u2212 (demote.foldl (fun acc q =>\n              acc + (match wps.lookup q with | some w => w | none => 0)) 0)"
assert old in s, "the multi-line match not found"
s = s.replace(old, "        \u2212 (demote.foldl (fun acc q => acc + demotedW wps q) 0)")

anchor = "/-- O2'"
i = s.find(anchor)
assert i >= 0, "the O2 anchor not found"
helper = """/-- The demoted weight of a point under the old dual (0 if absent). -/
def demotedW (wps : List (List Bool \u00d7 Nat)) (q : List Bool) : Nat :=
  match wps.lookup q with | some w => w | none => 0

"""
s = s[:i] + helper + s[i:]
p.write_text(s, encoding="utf-8")
print("helper extracted; theorem single-line")
