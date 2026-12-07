"""Emit ReceiptTau16.lean — the n=16 window's geometry-route receipt — from the
banked harness output record/data/weak_dual_pairs_n16.json (the weak_dual_pairs.py
n16 window's pair-witness census: COMPLETE 171/171 at s=18 and 190/190 at s=19).

The generator weak_dual_receipts_gen.py is reused verbatim (the same Section /
write_file machinery that emitted the landed ReceiptTau12.lean / ReceiptTau10.lean);
the rung dicts are enriched with their provenance keys. All-1 duals (integral,
mass s+1 > s at both rungs) — the unscaled path.

Filter-level instrument only. No P vs NP claim and no P != NP claim anywhere.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "PvNP-Lean" / "runs" / "instruments"))

import weak_dual_receipts_gen as g  # noqa: E402

bank = json.loads((g.DATA / "weak_dual_pairs_n16.json").read_text())

for k, rung in bank.items():
    rung["source_file"] = "record/data/rung_n16_results.jsonl (the 16-bit rows)"
    rung["source_row"] = f"s={k}"
    rung["window"] = "n16"

sections = [
    {"sec": g.Section("ReceiptTau16", "s18_", bank["18"], scaled=False),
     "receipt": "receipt_tau16_s18",
     "comment": ("THE n=16 WINDOW'S RECEIPT at the s=18 rung: every 18-term DNF "
                 "errs somewhere on the A-set (the all-1 dual shape: mass "
                 "19 > 18, so tau(16) >= 19 at this certificate).")},
    {"sec": g.Section("ReceiptTau16", "s19_", bank["19"], scaled=False),
     "receipt": "receipt_tau16",
     "comment": ("THE n=16 WINDOW'S RECEIPT at the s=19 rung (the deepest banked "
                 "16-bit row): every 19-term DNF errs somewhere on the A-set "
                 "(the all-1 dual shape: mass 20 > 19, so tau(16) >= 20 at this "
                 "certificate).")},
]
g.write_file("ReceiptTau16", sections, g.OUTDIR / "ReceiptTau16.lean")
