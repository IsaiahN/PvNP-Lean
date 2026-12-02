import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

# THE DEF-UPGRADE (runs 267->322, finally executed): Statement:486's def covers
# 1,024 of the 65,536 slots; the FULL scan is the 32-AND the composition names.
st = Path("LeanReceipts/LeanReceipts/Statement.lean")
s = st.read_text(encoding="utf-8")
old = "def ReceiptRung12w : Prop := allW12 10 0 = true"
new = """def ReceiptRung12w : Prop :=
    (allW12 11 0 = true)
      \u2227 (allW12 11 2048 = true)
      \u2227 (allW12 11 4096 = true)
      \u2227 (allW12 11 6144 = true)
      \u2227 (allW12 11 8192 = true)
      \u2227 (allW12 11 10240 = true)
      \u2227 (allW12 11 12288 = true)
      \u2227 (allW12 11 14336 = true)
      \u2227 (allW12 11 16384 = true)
      \u2227 (allW12 11 18432 = true)
      \u2227 (allW12 11 20480 = true)
      \u2227 (allW12 11 22528 = true)
      \u2227 (allW12 11 24576 = true)
      \u2227 (allW12 11 26624 = true)
      \u2227 (allW12 11 28672 = true)
      \u2227 (allW12 11 30720 = true)
      \u2227 (allW12 11 32768 = true)
      \u2227 (allW12 11 34816 = true)
      \u2227 (allW12 11 36864 = true)
      \u2227 (allW12 11 38912 = true)
      \u2227 (allW12 11 40960 = true)
      \u2227 (allW12 11 43008 = true)
      \u2227 (allW12 11 45056 = true)
      \u2227 (allW12 11 47104 = true)
      \u2227 (allW12 11 49152 = true)
      \u2227 (allW12 11 51200 = true)
      \u2227 (allW12 11 53248 = true)
      \u2227 (allW12 11 55296 = true)
      \u2227 (allW12 11 57344 = true)
      \u2227 (allW12 11 59392 = true)
      \u2227 (allW12 11 61440 = true)
      \u2227 (allW12 11 63488 = true)"""
assert s.count(old) == 1, f"def found {s.count(old)} times"
st.write_text(s.replace(old, new), encoding="utf-8")
print("Statement.lean: ReceiptRung12w upgraded to the full 32-AND scan")

# the composition's receipt: alias the banked And-chain proof (no eval)
rw = Path("LeanReceipts/LeanReceipts/Rung12w.lean")
s2 = rw.read_text(encoding="utf-8")
old2 = "theorem receipt_scan_rung12w : ReceiptRung12w := rfl"
new2 = ("theorem receipt_scan_rung12w : ReceiptRung12w :=\n"
        "  -- THE DEF-UPGRADE ALIAS (run 322): the def now IS the 32-AND this\n"
        "  -- file's Full-form names; the banked And-intro chain proves it with\n"
        "  -- zero kernel-evals.\n"
        "  receipt_scan_rung12w_full")
assert s2.count(old2) == 1, f"rfl found {s2.count(old2)} times"
rw.write_text(s2.replace(old2, new2), encoding="utf-8")
print("Rung12w.lean: receipt_scan_rung12w aliased to the banked And-chain")
